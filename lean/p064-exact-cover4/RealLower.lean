import RealBridge
namespace CubeCover4
open Finset
noncomputable def triple (p q r : RealPlane) (v : Fin 16) : ℝ :=
  p.eval v*q.eval v*r.eval v

def sign (v : Fin 16) : ℝ :=
  if v.val ∈ ([0,3,5,6,9,10,12,15] : List Nat) then 1 else -1

theorem sign_nz (v : Fin 16) : sign v≠0 := by
  unfold sign
  split_ifs <;> norm_num

/-- Four successive Boolean finite differences kill a product of three
    affine-linear factors. This is the n=4 Alon-Furedi lower-bound argument,
    using no restrictions on real coefficients. -/
theorem alternating (p q r : RealPlane) :
    ∑ v : Fin 16, sign v * triple p q r v = 0 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [sign,triple,RealPlane.eval,coordR,Nat.testBit]
  ring

theorem no_single_missing_by_three (p q r : RealPlane) (v : Fin 16)
    (hm : triple p q r v ≠ 0)
    (hzero : ∀ w : Fin 16, w≠v → triple p q r w=0) : False := by
  have hh := alternating p q r
  rw [Finset.sum_eq_single v (by intro b hb hne; rw [hzero b hne,mul_zero])
      (by intro h; exact (h (Finset.mem_univ v)).elim)] at hh
  exact (mul_ne_zero (sign_nz v) hm) hh

def dummy : RealPlane := ⟨0,0,0,0,-1⟩
theorem dummy_eval (v : Fin 16) : dummy.eval v=1 := by simp [dummy,RealPlane.eval]

theorem no_short_real_cover (v : Fin 16) : ¬ ExactRealCover (Finset.univ.erase v) 3 := by
  rintro ⟨ps,hlen,_,hcover⟩
  let p := ps[0]?.getD dummy
  let q := ps[1]?.getD dummy
  let r := ps[2]?.getD dummy
  have hmiss : ∀ t∈ps, RealPlane.eval t v≠0 := by
    intro t ht ht0
    have hh := (hcover v).mpr ⟨t,ht,ht0⟩
    simp at hh
  have hD (i : Nat) : ((ps[i]?).getD dummy).eval v≠0 := by
    by_cases hi : i<ps.length
    · rw [List.getElem?_eq_getElem hi,Option.getD_some]
      exact hmiss _ (List.getElem_mem hi)
    · rw [List.getElem?_eq_none (by omega),Option.getD_none,dummy_eval]
      norm_num
  have hpqr : triple p q r v≠0 :=
    mul_ne_zero (mul_ne_zero (hD 0) (hD 1)) (hD 2)
  apply no_single_missing_by_three p q r v hpqr
  intro w hw
  have hh : w∈Finset.univ.erase v := by simp [hw]
  obtain ⟨z,hz,he⟩ := (hcover w).mp hh
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hz
  have h3 : i<3 := by omega
  interval_cases i
  · have h' : p.eval w=0 := by simpa [p,List.getElem?_eq_getElem hi] using he
    simp [triple,h']
  · have h' : q.eval w=0 := by simpa [q,List.getElem?_eq_getElem hi] using he
    simp [triple,h']
  · have h' : r.eval w=0 := by simpa [r,List.getElem?_eq_getElem hi] using he
    simp [triple,h']
#print axioms alternating
#print axioms no_short_real_cover
end CubeCover4


