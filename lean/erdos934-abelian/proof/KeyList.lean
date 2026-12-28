import FastReject
namespace Erdos934.AbelianSix
section
variable {G : Type*} [AddCommGroup G] [DecidableEq G] {n : ℕ}
variable (d : Fin n → G) (key : G → ℕ)
def expectedKeyList3 (W : Finset (Fin n × Fin n × Fin n)) (a : Fin n) : List (Fin n × Fin n) :=
  let R := (List.ofFn (fun i : Fin n => i)).filter (fun b => decide (IsRep d key b))
  (R.flatMap (fun b => R.map (fun c => (b,c)))).filter
    (fun v => decide (IsRep d key a ∧ a<v.1 ∧ v.1<v.2 ∧ (a,v.1,v.2) ∉ W))

theorem expectedKeyList3_mem (W : Finset (Fin n × Fin n × Fin n)) (a : Fin n) (v : Fin n × Fin n) :
    v ∈ expectedKeyList3 d key W a ↔ v ∈ expected3 d key W a := by
  rcases v with ⟨b,c⟩
  simp [expectedKeyList3,expected3,List.mem_flatMap,List.mem_filter,List.mem_map,
    List.mem_ofFn,Finset.mem_filter,Finset.mem_product,Prod.mk.injEq,and_assoc]

theorem keysFromList3_sound (W : Finset (Fin n × Fin n × Fin n)) (a : Fin n)
    (rows : List (RejectRow3 n))
    (h : rows.map (fun r => (r.b,r.c)) = expectedKeyList3 d key W a) :
    rowKeys3 rows = expected3 d key W a := by
  have eq : rowKeys3 rows = (rows.map (fun r => (r.b,r.c))).toFinset := by
    ext v
    simp [rowKeys3,List.mem_map]
  rw [eq,h]
  ext v
  rw [List.mem_toFinset]
  exact expectedKeyList3_mem d key W a v
end
#print axioms keysFromList3_sound
end Erdos934.AbelianSix
