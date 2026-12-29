#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")"
root="$(realpath ../hughes-lean435)"
export LEAN_NUM_THREADS=1 LEAN_PATH="$PWD"
for pkg in "$root/upstream/.lake/packages/"*; do [[ ! -d "$pkg/.lake/build/lib/lean" ]] || LEAN_PATH="$LEAN_PATH:$pkg/.lake/build/lib/lean"; done
test "$(awk '/MemAvailable/{print $2}' /proc/meminfo)" -ge 4194304
test "$(df -Pk .|awk 'END{print $4}')" -ge 1048576
mod="$1"
log="$mod-$(date +%s%N).log"
set +e
python - "$root/lean-4.35.0-linux/bin/lean" "$mod" <<'PY' >"$log" 2>&1
import sys,time,resource,subprocess,json
lean,mod=sys.argv[1:];start=time.monotonic()
try:
 p=subprocess.run([lean,'-j1','-M4096','-o',mod+'.olean',mod+'.lean'],timeout=180)
 rc=p.returncode
except subprocess.TimeoutExpired:rc=124
print(json.dumps({'module':mod,'elapsed_s':round(time.monotonic()-start,3),'peak_rss_kib':resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss,'exit':rc}),flush=True)
sys.exit(rc)
PY
rc=$?
set -e
cat "$log"
if [[ $rc = 0 ]]; then cp "$log" "$mod.log"; fi
exit "$rc"
