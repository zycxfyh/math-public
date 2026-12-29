"""Exercise the scheduler with fake work only, including on non-Linux hosts."""
from graphlib import CycleError
from threading import Barrier, Lock
from unittest import TestCase
from unittest.mock import patch

from scheduler import Budget, ranks, schedule


def plenty():
    return Budget(4, 16000, 14000, 2000)


class Scheduling(TestCase):
    def test_cpu_memory_and_observed_peak_bound_admission(self):
        self.assertEqual(plenty().free_slots(0), 4)
        self.assertEqual(plenty().free_slots(3), 1)
        self.assertEqual(Budget(4, 16000, 6000, 2000).free_slots(0), 1)
        self.assertEqual(Budget(4, 16000, 3000, 2000).free_slots(0), 0)
        self.assertEqual(Budget(4, 16000, 14000, 4200).free_slots(0), 2)
        self.assertEqual(Budget(4, 16000, 14000, 4800).free_slots(0), 1)
        self.assertEqual(Budget(2, 16000, 14000, 2000).free_slots(0), 2)

    def test_critical_path_first(self):
        graph = {"A": [], "B": [], "C": ["B"], "D": ["C"]}
        weights = {"A": 3, "B": 1, "C": 2, "D": 2}
        self.assertEqual(ranks(graph, weights), {"A": 3, "B": 5, "C": 4, "D": 2})
        order = []
        schedule(graph, weights, lambda m, t: order.append(m),
                 lambda: Budget(1, 16000, 14000, 1000))
        self.assertEqual(order, ["B", "C", "A", "D"])

    def test_fork_join_and_dynamic_thread_assignment(self):
        graph = {"base": [], "a": ["base"], "b": ["base"], "top": ["a", "b"]}
        fork = Barrier(2, timeout=5)
        finished, lock = {}, Lock()

        def work(name, threads):
            with lock:
                self.assertTrue(all(dep in finished for dep in graph[name]))
            if name in ("a", "b"):
                fork.wait()  # both independent modules must actually be in flight
            with lock:
                finished[name] = threads

        self.assertEqual(schedule(graph, dict.fromkeys(graph, 1), work, plenty), (2, 4))
        self.assertEqual(finished, {"base": 4, "a": 2, "b": 2, "top": 4})

    def test_adapt_to_memory_pressure_then_recover(self):
        graph = {"A": [], "B": ["A"], "C": ["B"]}
        seen = []

        def observe():
            return Budget(4, 16000, 6000, 2000) if len(seen) == 1 else plenty()

        schedule(graph, dict.fromkeys(graph, 1), lambda m, t: seen.append((m, t)), observe)
        self.assertEqual(seen, [("A", 4), ("B", 1), ("C", 4)])

    def test_predecessor_failure_and_cycles_block_dependants(self):
        ran = []

        def fail(name, threads):
            ran.append(name)
            raise ValueError("deliberate failure")

        with self.assertRaisesRegex(ValueError, "deliberate"):
            schedule({"A": [], "B": ["A"]}, {"A": 1, "B": 1}, fail, plenty)
        with self.assertRaises(CycleError):
            schedule({"A": ["B"], "B": ["A"]}, {"A": 1, "B": 1}, fail, plenty)
        self.assertEqual(ran, ["A"])

    @patch("scheduler.time.sleep")
    @patch("scheduler.time.monotonic", side_effect=[0, 0, 61])
    def test_sustained_pressure_fails_without_launching_a_child(self, clock, sleep):
        with self.assertRaisesRegex(RuntimeError, "No safe compiler slot"):
            schedule({"A": []}, {"A": 1}, self.fail, lambda: Budget(4, 16000, 512, 0))
        sleep.assert_called_once()
