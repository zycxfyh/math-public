/- Exact certificate catalog. All checks are finite explicit proof-tree validation,
   not enumeration of colour assignments or a trusted solver. -/
import FCSSWSixCertGroup0
import FCSSWSixCertGroup1
import FCSSWSixCertGroup2
namespace FCSSWSix

def reps : List Nat := [0,1,2,3,5,6,7,9,11,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,48,49,50,51,53,54,55,57,59,63,128,129,131,133,134,135,137,139,143,149,150,151,155,158,159,191]
def catalog : List (Nat × Cert) := bucket0 ++ bucket1 ++ bucket2 ++ bucket3 ++ bucket4 ++ bucket5 ++ bucket6 ++ bucket7 ++ bucket8
theorem catalog_reps : catalog.map Prod.fst=reps := by decide
theorem catalog_checked : catalog.all (fun z => check z.1 id z.2)=true := by
  simp only [catalog,List.all_append,bucket0_checked,bucket1_checked,bucket2_checked,bucket3_checked,bucket4_checked,bucket5_checked,bucket6_checked,bucket7_checked,bucket8_checked,Bool.true_and,Bool.and_true]

theorem representative_refuted {C : Type*} [Fintype C] (hC : Fintype.card C≤3)
    (m : Nat) (hm : m∈reps) (f : Ix→C) (h : SixChecks m f) : False := by
  have hm' : m∈catalog.map Prod.fst := by rwa [catalog_reps]
  obtain ⟨z,hz,he⟩ := List.mem_map.mp hm'
  have hcheck := (List.all_eq_true.mp catalog_checked) z hz
  have hG : SixChecks z.1 f := by rwa [he]
  exact certificate_from_empty hC hG z.2 hcheck

end FCSSWSix
