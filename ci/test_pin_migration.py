import hashlib,os,pathlib,subprocess,sys,tempfile,unittest,json
HERE=pathlib.Path(__file__).resolve().parent
OLD="Lean v4.35.0 eb6cafb7290e8bd5f2937522d8d804f58f02bafc\nMathlib 56a005855ea17e0b0958f73ec801ae140b0a1679\n"
LATEST="Lean v4.38.0-rc2 f0762daa887268d43a6198ba4c4eed7f8e3ad59b\nMathlib b7808c32e98265187e4a9da8ff7380cebbf94efc\n"
GROUPS=("a-proof","b-proof","c-proof")
def run(root,*args):
 return subprocess.check_output(["git","-C",str(root),*args],stderr=subprocess.STDOUT).decode().strip()
def put(root,p,s):
 f=root/p;f.parent.mkdir(parents=True,exist_ok=True);f.write_bytes(s.encode())
def sums(root,g):
 p=root/"lean"/g
 names=("PIN.txt",g[0].upper()+".lean")
 put(root,f"lean/{g}/SHA256SUMS","".join(hashlib.sha256((p/n).read_bytes()).hexdigest()+"  "+n+"\n" for n in names))
def setup(root,foreign=False,owners=GROUPS):
 run(root,"init","-q");run(root,"config","user.name","Synthetic fixture");run(root,"config","user.email","fixture@example.invalid");run(root,"config","core.autocrlf","false");run(root,"config","commit.gpgsign","false")
 for f in ("plan.py","catalog.py","toolchain.py"):
  p=HERE/f;b=p.read_bytes()
  if f=="catalog.py" and foreign:b=b.replace(b"FOREIGN = {}",b"FOREIGN = {'b-proof': {'a-proof': ('A',)}}")
  q=root/"ci"/f;q.parent.mkdir(exist_ok=True);q.write_bytes(b)
 rows=[]
 for g in owners:
  n=g[0].upper()
  put(root,f"lean/{g}/PIN.txt",OLD)
  put(root,f"lean/{g}/{n}.lean",f"theorem {n} : True := True.intro\n")
  sums(root,g);rows.append({"file":f"{g}/{n}.lean","declaration":n,"axioms":[],"sorry_count":0})
 put(root,"lean/formalization.yaml",json.dumps({"status":{"main_results":rows}})+"\n")
 run(root,"add",".");run(root,"commit","-qm","fixture original");return run(root,"rev-parse","HEAD")
def migrate(root,g="a-proof",pin=LATEST):
 put(root,f"lean/{g}/PIN.txt",pin);sums(root,g)
def check_case(case):
 with tempfile.TemporaryDirectory(prefix="mathpublic-pin-case-") as tmp:
  outer=pathlib.Path(tmp);root=outer/"repo";root.mkdir();owners=("hughes-normal65-onset","b-proof","c-proof") if case=="hughes" else GROUPS;base=setup(root,case=="foreign",owners)
  migrate(root,g=owners[0],pin=OLD+"unknown\n" if case=="unknown" else LATEST)
  if case=="source":
   put(root,"lean/a-proof/A.lean","theorem A : True := by trivial\n");sums(root,"a-proof")
  if case=="foreign-edit":
   put(root,"lean/c-proof/C.lean","theorem C : True := by trivial\n");sums(root,"c-proof")
  if case=="shared":put(root,"ci/shared.py","# unknown policy\n")
  if case=="marker":put(root,"lean/a-proof/lean-toolchain","leanprover/lean4:v4.38.0-rc2\n")
  if case=="catalogue":
   p=root/"lean/formalization.yaml";z=json.loads(p.read_text());z["status"]["main_results"][1]["axioms"]=["propext"];p.write_text(json.dumps(z)+"\n")
  if case=="extra":put(root,"lean/a-proof/Extra.txt","unknown\n")
  if case=="executable":
   run(root,"add",".");run(root,"update-index","--chmod=+x","lean/a-proof/PIN.txt")
  else:run(root,"add",".")
  run(root,"commit","-qm","fixture migration")
  if case=="dirty":put(root,"lean/a-proof/README.md","untracked dirty\n")
  # GITHUB_OUTPUT must be outside repo to avoid changing clean-check semantics.
  output=outer/"planner-output.txt"
  if output.exists():output.unlink()
  env={**os.environ,"GITHUB_EVENT_NAME":"pull_request","BASE_SHA":base,"GITHUB_OUTPUT":str(output),"PYTHONDONTWRITEBYTECODE":"1"}
  for name in ("GITHUB_ACTIONS", "GITHUB_SHA", "GITHUB_EVENT_PATH", "GITHUB_REF",                      "GITHUB_BASE_REF", "GITHUB_HEAD_REF", "GITHUB_REPOSITORY"):
   env.pop(name, None)
  out=subprocess.run([sys.executable,"-B",str(root/"ci/plan.py")],cwd=root,env=env,capture_output=True,text=True)
  if out.returncode:raise AssertionError(out.stdout+out.stderr)
  line=output.read_text().strip();chosen=json.loads(line.removeprefix("groups="))
  return set(chosen)
class PinMigration(unittest.TestCase):
 def test_hughes(self):self.assertEqual(check_case("hughes"),{"hughes-normal65-onset","b-proof","c-proof"})
 def test_one(self):self.assertEqual(check_case("one"),{"a-proof"})
 def test_source(self):self.assertEqual(check_case("source"),{"a-proof"})
 def test_foreign(self):self.assertEqual(check_case("foreign"),{"a-proof","b-proof"})
 def test_foreign_edit(self):self.assertEqual(check_case("foreign-edit"),set(GROUPS))
 def test_unknown(self):self.assertEqual(check_case("unknown"),set(GROUPS))
 def test_shared(self):self.assertEqual(check_case("shared"),set(GROUPS))
 def test_marker(self):self.assertEqual(check_case("marker"),set(GROUPS))
 def test_catalogue(self):self.assertEqual(check_case("catalogue"),set(GROUPS))
 def test_extra(self):self.assertEqual(check_case("extra"),set(GROUPS))
 def test_dirty(self):self.assertEqual(check_case("dirty"),set(GROUPS))
 def test_executable(self):self.assertEqual(check_case("executable"),set(GROUPS))
if __name__=="__main__":unittest.main(verbosity=2)
