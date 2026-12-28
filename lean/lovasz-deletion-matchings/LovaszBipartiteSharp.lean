import LovaszBipartiteLower
import LovaszBipartiteConstruction
import LovaszBipartiteParity

namespace LovaszMin.BipartiteSharp
open Classical LovaszBipartiteTreeCount LovaszBipartiteConstruction
open BipartiteLower BipartitePairing BipartiteParity
noncomputable section

def zeroFin (q : ℕ) (hq : 0<q) : Fin q := ⟨0,hq⟩

/-- Numeric family lifted to the true finite type with exact high count. -/
theorem finite_parent_family_exact (q d h : ℕ) (hq : 0<q)
    (hqb : 2*h+2≤q) (hd : h+2≤d) (hdq : d≤q) :
    ∃ S X : Finset (Fin q), ∃ (p : Fin q→Fin q) (rank : Fin q→ℕ),
      zeroFin q hq∈S ∧ zeroFin q hq∈X ∧ X⊆S ∧ X.card=d ∧
      (∀ u∈S.erase (zeroFin q hq),p u∈S ∧ rank (p u)<rank u) ∧
      (∀ v∈S, childDegree S (zeroFin q hq) p v=0 → v∈X) ∧
      (highSet S (zeroFin q hq) (childDegree S (zeroFin q hq) p)).card=h := by
  classical
  obtain ⟨S,X,p,k,hr,hrX,hXS,hSq,hSrange,hXc,hp,hmark,hh⟩ :=
    explicit_parent_family q d h hqb hd hdq
  let r := zeroFin q hq
  let S' := (Finset.univ : Finset (Fin q)).filter (fun u=>u.val∈S)
  let X' := (Finset.univ : Finset (Fin q)).filter (fun u=>u.val∈X)
  have lift_ok (u : Fin q) (hu : u.val∈S.erase 0) : p u.val < q :=
    Finset.mem_range.mp (hSrange (hp u.val hu).1)
  let p' (u : Fin q) := if hu : u.val∈S.erase 0 then ⟨p u.val,lift_ok u hu⟩ else r
  let k' (u : Fin q) := k u.val
  have hS' (u : Fin q) : u∈S' ↔ u.val∈S := by simp [S']
  have hX' (u : Fin q) : u∈X' ↔ u.val∈X := by simp [X']
  have herase (u : Fin q) : u∈S'.erase r ↔ u.val∈S.erase 0 := by
    rw [Finset.mem_erase,Finset.mem_erase,hS']
    have he : u=r ↔ u.val=0 := by
      constructor
      · intro hh; subst u; rfl
      · intro hh; exact Fin.ext hh
    exact ⟨fun h=>⟨fun e=>h.1 (he.mpr e),h.2⟩,fun h=>⟨fun e=>h.1 (he.mp e),h.2⟩⟩
  have hXimg : X'.image Fin.val = X := by
    ext x
    constructor
    · rintro hx
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
      exact (hX' u).mp hu
    · intro hx
      refine Finset.mem_image.mpr ⟨⟨x,Finset.mem_range.mp (hSrange (hXS hx))⟩,?_ ,rfl⟩
      exact (hX' _).mpr hx
  have hchild (v : Fin q) : childDegree S' r p' v = childDegree S 0 p v.val := by
    have heq : (((S'.erase r).filter fun u=>p' u=v).image Fin.val) =
        ((S.erase 0).filter fun u=>p u=v.val) := by
      ext x
      constructor
      · intro hx
        obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨he,hev⟩ := Finset.mem_filter.mp hu
        have hn := (herase u).mp he
        have hval : (p' u).val=p u.val := by simp only [p',dite_eq_left hn]
        exact Finset.mem_filter.mpr ⟨hn,by rw [←hval,hev]⟩
      · intro hx
        obtain ⟨hu,hpv⟩ := Finset.mem_filter.mp hx
        let u : Fin q := ⟨x,Finset.mem_range.mp (hSrange (Finset.mem_erase.mp hu).2)⟩
        have hval : (p' u).val=p u.val := by
          have hu' : u.val∈S.erase 0 := hu
          simp only [p',dite_eq_left hu']
        exact Finset.mem_image.mpr ⟨u,Finset.mem_filter.mpr ⟨(herase u).mpr hu,
          Fin.ext (hval.trans hpv)⟩,rfl⟩
    unfold childDegree
    rw [←heq,Finset.card_image_of_injective _ Fin.val_injective]
  have hHimg : (highSet S' r (childDegree S' r p')).image Fin.val =
      highSet S 0 (childDegree S 0 p) := by
    ext x
    have hhi (u : Fin q) : High r (childDegree S' r p') u ↔
        High 0 (childDegree S 0 p) u.val := by
      unfold High
      rw [hchild]
      have he : u=r ↔ u.val=0 := by
        constructor
        · intro h; subst u; rfl
        · intro h; exact Fin.ext h
      by_cases h : u=r
      · rw [ite_eq_left h,ite_eq_left (he.mp h)]
      · rw [ite_eq_right h,ite_eq_right (fun hh => h (he.mpr hh))]
    constructor
    · intro hx
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hu,hh⟩ := Finset.mem_filter.mp hu
      exact Finset.mem_filter.mpr ⟨(hS' u).mp hu,(hhi u).mp hh⟩
    · intro hx
      obtain ⟨hu,hh⟩ := Finset.mem_filter.mp hx
      let u : Fin q := ⟨x,Finset.mem_range.mp (hSrange hu)⟩
      exact Finset.mem_image.mpr ⟨u,Finset.mem_filter.mpr ⟨(hS' u).mpr hu,(hhi u).mpr hh⟩,rfl⟩
  refine ⟨S',X',p',k', (hS' r).mpr hr,(hX' r).mpr hrX,
    (fun u hu=>(hS' u).mpr (hXS ((hX' u).mp hu))),?_,?_,?_,?_⟩
  · rw [←hXimg,Finset.card_image_of_injective _ Fin.val_injective] at hXc
    exact hXc
  · intro u hu
    have he := (herase u).mp hu
    have hpp := hp u.val he
    have hval : (p' u).val=p u.val := by simp only [p',dite_eq_left he]
    exact ⟨(hS' _).mpr (hval.symm ▸ hpp.1),by simpa [k',hval] using hpp.2⟩
  · intro v hv hz
    rw [hchild] at hz
    exact (hX' _).mpr (hmark v.val ((hS' v).mp hv) hz)
  · rw [←hHimg,Finset.card_image_of_injective _ Fin.val_injective] at hh
    exact hh

theorem singleton_parent_family (q : ℕ) (hq : 0<q) :
    ∃ S X : Finset (Fin q), ∃ (p : Fin q→Fin q) (rank : Fin q→ℕ),
      zeroFin q hq∈S ∧ zeroFin q hq∈X ∧ X⊆S ∧ X.card=1 ∧
      (∀ u∈S.erase (zeroFin q hq),p u∈S ∧ rank (p u)<rank u) ∧
      (∀ v∈S,childDegree S (zeroFin q hq) p v=0 → v∈X) ∧
      (highSet S (zeroFin q hq) (childDegree S (zeroFin q hq) p)).card=0 := by
  classical
  refine ⟨{zeroFin q hq},{zeroFin q hq},id,fun _=>0,by simp,by simp,le_rfl,by simp,?_,?_,?_⟩
  · intro u hu; simp at hu
  · intro v hv _; exact hv
  · simp [highSet,High,childDegree]

/-- Exact attainment on an explicit native type of odd cardinal 2q−1,
with d distinct singleton roots. -/
theorem sharp_distinct_roots (q d : ℕ) (hq : 0<q) (hd : 0<d) (hdq : d≤q) :
    ∃ G : SimpleGraph (Vertices (zeroFin q hq)), ∃ roots : Fin d → Vertices (zeroFin q hq),
      Function.Injective roots ∧ NativeBipartite G ∧
      (∀ i, ∃ M : G.Subgraph,
        M.verts = (↑({roots i} : Finset _) : Set _)ᶜ ∧ M.IsMatching) ∧
      (∀ a b, G.Adj a b → ∃ i, ¬∃ M : (nativeRemove G a b).Subgraph,
        M.verts = (↑({roots i} : Finset _) : Set _)ᶜ ∧ M.IsMatching) ∧
      (Finset.univ.filter (fun v=>3≤G.degree v)).card = min (d-2) ((2*q-1-3)/4) := by
  classical
  let h := min (d-2) ((2*q-1-3)/4)
  have hFamily : ∃ S X : Finset (Fin q), ∃ (p : Fin q→Fin q) (rank : Fin q→ℕ),
      zeroFin q hq∈S ∧ zeroFin q hq∈X ∧ X⊆S ∧ X.card=d ∧
      (∀ u∈S.erase (zeroFin q hq),p u∈S ∧ rank (p u)<rank u) ∧
      (∀ v∈S, childDegree S (zeroFin q hq) p v=0 → v∈X) ∧
      (highSet S (zeroFin q hq) (childDegree S (zeroFin q hq) p)).card=h := by
    by_cases he : d=1
    · subst d
      simpa [h] using singleton_parent_family q hq
    · have hd2 : 2≤d := by omega
      have hh1 : h ≤ d-2 := min_le_left _ _
      have hh2 : h ≤ (2*q-1-3)/4 := min_le_right _ _
      exact finite_parent_family_exact q d h hq (by omega) (by omega) hdq
  obtain ⟨S,X,p,rk,hr,hrX,hXS,hXd,hp,hmark,hh⟩ := hFamily
  have hdec : (instDecidableEqFin q : DecidableEq (Fin q)) = Classical.decEq (Fin q) := Subsingleton.elim _ _
  rw [hdec] at hp hmark hh
  obtain ⟨G,rs,hinj,hb,ha,hm,hcount⟩ :=
    parent_family_witness S X (zeroFin q hq) p rk hr hrX hXS hp hmark
  have hcard : Fintype.card X=d := by simpa using hXd
  let e : Fin d ≃ X := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨G,rs∘e,hinj.comp e.injective,hb,(fun i=>ha (e i)),?_,?_⟩
  · intro a b he
    obtain ⟨i,hi⟩ := hm a b he
    refine ⟨e.symm i,?_⟩
    simpa [Function.comp_def] using hi
  · rw [hdec]
    exact hcount.trans hh

#print axioms finite_parent_family_exact
#print axioms singleton_parent_family
#print axioms sharp_distinct_roots
end
end LovaszMin.BipartiteSharp
