"""Critical-path list scheduling for one proof DAG on one hosted Linux runner."""
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from dataclasses import dataclass
from graphlib import TopologicalSorter
from heapq import heappop, heappush
import os
from pathlib import Path
import time


@dataclass(frozen=True)
class Budget:
    cpus: int
    total: int  # memory quantities in MiB
    available: int
    peak: int

    def free_slots(self, active):
        # Budget for both active and newly admitted threads. Do not count
        # memory still available during the startup of a child twice.
        reserve = max(1024, self.total // 5)
        cost = max(2048, (self.peak * 5 + 3) // 4)
        capacity = min(self.cpus, (self.total - reserve) // cost)
        return max(0, min(capacity - active, (self.available - reserve) // cost))


def sample():
    import resource  # Linux only, unit tests inject synthetic samples

    cpus = len(os.sched_getaffinity(0))
    mem = {s.split(":")[0]: int(s.split()[1]) // 1024
           for s in Path("/proc/meminfo").read_text().splitlines()}
    total, available = mem["MemTotal"], mem["MemAvailable"]
    # Respect any tighter cgroup v2 limits, including those of parent slices.
    root = Path("/sys/fs/cgroup")
    for line in Path("/proc/self/cgroup").read_text().splitlines():
        if not line.startswith("0::"):
            continue
        group = (root / line[3:].lstrip("/")).resolve()
        while group.is_relative_to(root):
            if (group / "cpu.max").is_file():
                quota, period = (group / "cpu.max").read_text().split()
                if quota != "max":
                    cpus = min(cpus, max(1, int(quota) // int(period)))
            if (group / "memory.max").is_file():
                bound = (group / "memory.max").read_text().strip()
                if bound != "max":
                    limit = int(bound) // 2**20
                    used = int((group / "memory.current").read_text()) // 2**20
                    total, available = min(total, limit), min(available, limit - used)
            group = group.parent
    peak = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss // 1024
    return Budget(cpus, total, available, peak)


def ranks(graph, weights):
    """Longest remaining weighted path. Nodes with larger ranks go first."""
    rank = weights.copy()
    for child in reversed(tuple(TopologicalSorter(graph).static_order())):
        for parent in graph[child]:
            rank[parent] = max(rank[parent], weights[parent] + rank[child])
    return rank


def schedule(graph, weights, compile_one, observe=sample):
    rank = ranks(graph, weights)
    sort = TopologicalSorter(graph)
    sort.prepare()
    ready, running = [], {}
    peak_jobs = peak_threads = completed = 0
    blocked_since = None
    with ThreadPoolExecutor(max_workers=observe().cpus) as pool:
        while sort.is_active():
            for name in sort.get_ready():
                heappush(ready, (-rank[name], name))
            active = sum(threads for _, threads in running.values())
            budget = observe()
            slots = budget.free_slots(active)
            count = min(len(ready), slots)
            if count:
                # Wide frontiers get separate processes. Divide spare threads
                # across the ready modules when the dependency chain narrows.
                each, extra = divmod(slots, count)
                for i in range(count):
                    _, name = heappop(ready)
                    threads = each + (i < extra)
                    future = pool.submit(compile_one, name, threads)
                    running[future] = name, threads
                peak_jobs = max(peak_jobs, len(running))
                peak_threads = max(peak_threads, active + slots)
            if not running:
                if blocked_since is None:
                    blocked_since = time.monotonic()
                    print(f"Waiting for available memory: {budget}")
                if time.monotonic() - blocked_since >= 60:
                    raise RuntimeError(f"No safe compiler slot after 60 seconds: {budget}")
                time.sleep(2)
                continue
            blocked_since = None
            done, _ = wait(running, return_when=FIRST_COMPLETED)
            for future in done:
                name, threads = running.pop(future)
                future.result()  # A failed compile must never release its dependants.
                sort.done(name)
                completed += 1
                print(f"[{completed}/{len(graph)}] {name} (-j{threads})")
    if completed != len(graph):
        raise RuntimeError("Incomplete dependency graph")
    print(f"Peak parallel modules: {peak_jobs}, peak thread budget: {peak_threads}, "
          f"largest child RSS including setup: {observe().peak} MiB")
    return peak_jobs, peak_threads
