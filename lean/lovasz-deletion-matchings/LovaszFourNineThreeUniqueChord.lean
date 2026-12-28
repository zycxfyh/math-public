import LovaszFourNineThreeUniquePath

/- The original t=3 interval-matching swap actually needs uniqueness
   only for the two alternating colors. This module exposes that
   weaker premise and transports it through the actual permutation. -/
namespace LovaszMin.BasisCatalog
open Classical
noncomputable section

theorem pair_forbid_opposite_chord {n : ℕ} {g : Graph n} {q : I→Fin n}
    {ms : I→Fin n→Fin n} (hm : ∀ i,Matching g (some (q i)) (ms i))
    (unique : ∀ i, i=1∨i=2 → ∀ m, Matching g (some (q i)) m → m=ms i)
    (hpath : Along ms) {a b : ℕ} (hab:a+1 < b) (hb:b < n)
    (hp:a%2≠b%2) (hedge:AdjN g a b) : False := by
  let i := pathColor a
  let S := Interval a b
  have hS (x) (hx:S x) : x < n := by unfold S Interval at hx; omega
  have hq : ¬S (q i).val := by
    intro hbad
    have hfix := (coord_fixed (hm i) (q i).val (q i).isLt).mpr rfl
    have hne := (interval_inside_old hm hpath (by omega) hb hp hbad).2
    exact hne hfix
  have hclosed (x) (hx:S x) : S (coord (ms i) x) :=
    (interval_inside_old hm hpath (by omega) hb hp hx).1
  have hnew (x) (hx:S x) :
      S (flipOne a b x) ∧ flipOne a b (flipOne a b x)=x ∧
        AdjN g x (flipOne a b x) := by
    by_cases ha : x=a
    · subst x
      simp [S,Interval,flipOne,show b≠a by omega,show a ≤ b by omega,hedge]
    by_cases hb' : x=b
    · subst x
      simp [S,Interval,flipOne,show b≠a by omega,show a ≤ b by omega,adjN_symm hedge]
    have hx1:a < x := by unfold S Interval at hx; omega
    have hx2:x < b := by unfold S Interval at hx; omega
    obtain ⟨hn1,hn2,hinv,_⟩ := innerMate_laws (show a < b by omega) hp hx1 hx2
    have hn1' : innerMate a x≠a := by omega
    have hn2' : innerMate a x≠b := by omega
    simp [S,Interval,flipOne,ha,hb',hn1',hn2',hinv,
      show a ≤ innerMate a x by omega,show innerMate a x ≤ b by omega,
      innerMate_edge hm hpath (show a < b by omega) hb hp hx1 hx2]
  obtain ⟨m',hm',hpatch⟩ := coord_patch (hm i) S (flipOne a b)
      hS hq hclosed (fun x hx=>(hnew x hx).1)
      (fun x hx=>(hnew x hx).2.1) (fun x hx=>(hnew x hx).2.2)
  have hi : i=1∨i=2 := by
    unfold i pathColor
    split <;> simp
  have he := unique i hi m' hm' 
  have hp' := hpatch a (by omega)
  rw [he,if_pos (show S a from ⟨le_rfl,by omega⟩)] at hp'
  have hold := hpath a (by omega)
  change coord (ms i) a=a+1 at hold
  simp [flipOne] at hp'
  omega


theorem relabeled_inverse_general {n : ℕ} (e : Fin n≃Fin n) (g : Graph n) :
    encode e (decode (encode e.symm (decode g)))=g := by
  apply graph_ext
  intro a b
  have he : (encode e (decode (encode e.symm (decode g)))).adj a b=true ↔ g.adj a b=true := by
    rw [show e=(e.symm).symm from rfl,encode_relabel_adj,encode_relabel_adj]
    simp
  cases h1 : (encode e (decode (encode e.symm (decode g)))).adj a b <;>
    cases h2 : g.adj a b <;> simp_all

theorem labelMate_inverse_general {n : ℕ} (e : Fin n≃Fin n) (m : Fin n→Fin n) :
    labelMate e (labelMate e.symm m)=m := by
  funext x
  simp [labelMate]

theorem relabel_unique_general {n : ℕ} (e : Fin n≃Fin n)
    {g : Graph n} {r : Fin n} {m : Fin n→Fin n}
    (hu : ∀ p,Matching g (some r) p→p=m) :
    ∀ p,Matching (encode e.symm (decode g)) (some (e.symm r)) p→p=labelMate e m := by
  intro p hp
  have hinv := relabel_matching e.symm hp
  rw [Equiv.symm_symm,relabeled_inverse_general,Equiv.apply_symm_apply] at hinv
  have he := congrArg (labelMate e) (hu _ hinv)
  rwa [labelMate_inverse_general] at he

#print axioms pair_forbid_opposite_chord
#print axioms relabeled_inverse_general
#print axioms relabel_unique_general
end
end LovaszMin.BasisCatalog

namespace LovaszMin.FourNineThreeUniqueChord
open FourNineReduction FourNineCNF FourNineUnique
open BasisCatalog
open Classical
noncomputable section

theorem original_chord_same_parity {g : Graph 9} {ms : Test→W9→W9}
    (hm : ∀i,Matching g (fixed9 i) (ms i))
    {a b : Test} (ha : UniqueRoot g ms a) (hb : UniqueRoot g ms b)
    (e : Equiv.Perm W9)
    (hpath : ∀ (k : ℕ) (hk : k+1<9),
      ms (if k%2=0 then a else b) (e ⟨k,by omega⟩)=e ⟨k+1,hk⟩)
    {x y : W9} (hxy : x.val+1<y.val) (hedge : g.adj (e x) (e y)=true) :
    x.val%2=y.val%2 := by
  by_contra hp
  let triple : I→Test := fun i=>if i=1 then a else b
  let G := encode e.symm (decode g)
  let q : I→W9 := fun i=>e.symm (root9 (triple i))
  let M : I→W9→W9 := fun i=>labelMate e (ms (triple i))
  have hmatch (i : I) : Matching G (some (q i)) (M i) := relabel_matching e (hm (triple i))
  have hu (i : I) (hi : i=1∨i=2) : ∀ p,Matching G (some (q i)) p→p=M i := by
    rcases hi with rfl|rfl
    · exact relabel_unique_general e ha
    · exact relabel_unique_general e hb
  have hp' : Along M := by
    intro k hk
    have h := congrArg e.symm (hpath k hk)
    have h2 : e.symm (ms (if k%2=0 then a else b) (e ⟨k,by omega⟩))=⟨k+1,hk⟩ := by simpa using h
    have he := congrArg Fin.val h2
    by_cases hz : k%2=0 <;> simpa [coord,M,labelMate,triple,pathColor,hz,show k<9 by omega] using he
  have hg : AdjN G x.val y.val := ⟨x.isLt,y.isLt,(encode_relabel_adj e g x y).mpr hedge⟩
  exact pair_forbid_opposite_chord hmatch hu hp' hxy y.isLt hp hg

#print axioms original_chord_same_parity
end
end LovaszMin.FourNineThreeUniqueChord
