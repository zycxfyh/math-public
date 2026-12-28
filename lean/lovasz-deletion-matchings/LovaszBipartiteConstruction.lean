import LovaszBipartiteTreeCount

namespace LovaszBipartiteConstruction
open Classical LovaszBipartiteTreeCount
noncomputable section

/-- Heap nodes 1..2h+1 form the full binary subtree.
    Insert any extra active nodes along the stem 0--1; never change h. -/
def stemParent (b s u : ℕ) : ℕ :=
  if u=0 then 0 else
  if u=1 then (if b<s then s-1 else 0) else
  if u<b then u/2 else
  if u=b then 0 else u-1

def stemRank (b s u : ℕ) : ℕ :=
  if u=0 then 0 else if u<b then u+(s-b) else u-b+1

def childBlock (b s v : ℕ) : Finset ℕ :=
  ((Finset.range s).erase 0).filter fun u=>stemParent b s u=v

theorem stem_parent_valid {b s u : ℕ} (hb : 2≤b) (hbs : b≤s)
    (hu : 0<u) (hus : u<s) :
    stemParent b s u<s ∧
    stemRank b s (stemParent b s u)<stemRank b s u := by
  unfold stemParent stemRank
  split_ifs <;> omega

theorem root_children (h s : ℕ) (hs : 2*h+2≤s) :
    childBlock (2*h+2) s 0 =
      {if 2*h+2<s then 2*h+2 else 1} := by
  apply Finset.ext
  intro u
  change u ∈ (((Finset.range s).erase 0).filter (fun x => stemParent (2*h+2) s x = _) ) ↔ _
  rw [Finset.mem_filter, Finset.mem_erase, Finset.mem_range]
  simp only [
    Finset.mem_singleton,stemParent]
  split_ifs <;> omega

theorem branch_children (h s v : ℕ) (hs : 2*h+2≤s) (hv : 1≤v) (hh : v≤h) :
    childBlock (2*h+2) s v = {2*v,2*v+1} := by
  apply Finset.ext
  intro u
  change u ∈ (((Finset.range s).erase 0).filter (fun x => stemParent (2*h+2) s x = _) ) ↔ _
  rw [Finset.mem_filter, Finset.mem_erase, Finset.mem_range]
  simp only [
    Finset.mem_insert,Finset.mem_singleton,stemParent]
  split_ifs <;> omega

theorem leaf_children (h s v : ℕ) (hs : 2*h+2≤s)
    (hv : h<v) (hb : v<2*h+2) :
    childBlock (2*h+2) s v = ∅ := by
  apply Finset.ext
  intro u
  change u ∈ (((Finset.range s).erase 0).filter (fun x => stemParent (2*h+2) s x = _) ) ↔ _
  rw [Finset.mem_filter, Finset.mem_erase, Finset.mem_range]
  simp only [
    Finset.notMem_empty,stemParent]
  constructor
  · intro hh
    split_ifs at hh <;> omega
  · intro hf; exact hf.elim

theorem stem_children (h s v : ℕ) (hs : 2*h+2≤v) (hv : v<s) :
    childBlock (2*h+2) s v = {if v+1<s then v+1 else 1} := by
  apply Finset.ext
  intro u
  change u ∈ (((Finset.range s).erase 0).filter (fun x => stemParent (2*h+2) s x = _) ) ↔ _
  rw [Finset.mem_filter, Finset.mem_erase, Finset.mem_range]
  simp only [
    Finset.mem_singleton,stemParent]
  split_ifs <;> omega

theorem branch_count (h s : ℕ) (hs : 2*h+2≤s) :
    highSet (Finset.range s) 0 (childDegree (Finset.range s) 0 (stemParent (2*h+2) s)) =
      (Finset.range (h+1)).erase 0 := by
  ext v
  change (v∈(Finset.range s).filter (High 0
    (childDegree (Finset.range s) 0 (stemParent (2*h+2) s)))) ↔ _
  simp only [Finset.mem_filter,Finset.mem_range,Finset.mem_erase]
  by_cases hvs : v<s
  · by_cases hv0 : v=0
    · subst v
      have hd : childDegree (Finset.range s) 0 (stemParent (2*h+2) s) 0 = 1 := by
        change (childBlock (2*h+2) s 0).card=1
        rw [root_children h s hs]
        simp
      simp [High,hd]
    · by_cases hvh : v≤h
      · have h1 : 1≤v := by omega
        have hd : childDegree (Finset.range s) 0 (stemParent (2*h+2) s) v = 2 := by
          change (childBlock (2*h+2) s v).card=2
          rw [branch_children h s v hs h1 hvh]
          exact Finset.card_pair (by omega)
        simp [High,hv0,hvs,hd]
        omega
      · by_cases hvb : v<2*h+2
        · have hvh' : h<v := by omega
          have hd : childDegree (Finset.range s) 0 (stemParent (2*h+2) s) v = 0 := by
            change (childBlock (2*h+2) s v).card=0
            rw [leaf_children h s v hs hvh' hvb]
            simp
          simp [High,hv0,hvs,hd]
          omega
        · have hb : 2*h+2≤v := by omega
          have hd : childDegree (Finset.range s) 0 (stemParent (2*h+2) s) v = 1 := by
            change (childBlock (2*h+2) s v).card=1
            rw [stem_children h s v hb hvs]
            simp
          simp [High,hv0,hvs,hd]
          omega
  · simp [hvs]
    omega

def leafBlock (h : ℕ) : Finset ℕ :=
  (Finset.range (h+1)).image fun j=>h+1+j

theorem mem_leafBlock (h v : ℕ) : v∈leafBlock h ↔ h<v ∧ v<2*h+2 := by
  constructor
  · intro hv
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hv
    simp only [Finset.mem_range] at hj
    omega
  · intro hv
    apply Finset.mem_image.mpr
    refine ⟨v-(h+1),Finset.mem_range.mpr (by omega),by omega⟩

theorem card_leafBlock (h : ℕ) : (leafBlock h).card=h+1 := by
  unfold leafBlock
  rw [Finset.card_image_of_injective]
  · simp
  · intro x y hxy
    change h+1+x=h+1+y at hxy
    omega

theorem leaves_in_block (h s v : ℕ) (hs : 2*h+2≤s) (hvs : v<s)
    (hd : childDegree (Finset.range s) 0 (stemParent (2*h+2) s) v=0) :
    v∈leafBlock h := by
  apply (mem_leafBlock h v).mpr
  by_cases hv0 : v=0
  · subst v
    change (childBlock (2*h+2) s 0).card=0 at hd
    rw [root_children h s hs] at hd
    simp at hd
  · by_cases hvh : v≤h
    · have h1 : 1≤v := by omega
      change (childBlock (2*h+2) s v).card=0 at hd
      rw [branch_children h s v hs h1 hvh] at hd
      have hn : 2*v≠2*v+1 := by omega
      simp [hn] at hd
    · by_cases hvb : v<2*h+2
      · omega
      · have hb : 2*h+2≤v := by omega
        change (childBlock (2*h+2) s v).card=0 at hd
        rw [stem_children h s v hb hvs] at hd
        simp at hd

/-- Pure constructive tree witness for the lower bound.  The separate
    original matching expansion pairs all nonroot A vertices with B;
    unused q-S.card pairs are independent K2s. -/
theorem explicit_parent_family (q d h : ℕ)
    (hqb : 2*h+2≤q) (hd : h+2≤d) (hdq : d≤q) :
    ∃ S X : Finset ℕ, ∃ p rank : ℕ→ℕ,
      0∈S ∧ 0∈X ∧ X⊆S ∧ S.card≤q ∧ S⊆Finset.range q ∧ X.card=d ∧
      (∀ u∈S.erase 0,p u∈S ∧ rank (p u)<rank u) ∧
      (∀ v∈S, childDegree S 0 p v=0 → v∈X) ∧
      (highSet S 0 (childDegree S 0 p)).card=h := by
  classical
  let b := 2*h+2
  let s := max b d
  let S := Finset.range s
  have hbs : 2*h+2≤s := le_max_left _ _
  have hds : d≤s := le_max_right _ _
  have hsq : s≤q := max_le hqb hdq
  have hr : 0∉leafBlock h := by
    rw [mem_leafBlock]
    omega
  let M := insert 0 (leafBlock h)
  have hMc : M.card=h+2 := by
    simp [M,Finset.card_insert_of_notMem hr,card_leafBlock]
  have hMS : M⊆S := by
    intro v hv
    apply Finset.mem_range.mpr
    rcases Finset.mem_insert.mp hv with rfl|hv
    · omega
    · have hh := (mem_leafBlock h v).mp hv
      omega
  obtain ⟨X,hMX,hXS,hXc⟩ := Finset.exists_subsuperset_card_eq hMS
    (show M.card≤d by rw [hMc]; exact hd) (show d≤S.card by simpa [S] using hds)
  refine ⟨S,X,stemParent b s,stemRank b s,?_,?_,hXS,?_,?_,hXc,?_,?_,?_⟩
  · exact Finset.mem_range.mpr (by omega)
  · exact hMX (Finset.mem_insert_self _ _)
  · simpa [S] using hsq
  · exact Finset.range_mono hsq
  · intro u hu
    have hu' := Finset.mem_erase.mp hu
    have hus : u<s := Finset.mem_range.mp hu'.2
    have hh := stem_parent_valid (b:=b) (s:=s) (u:=u)
      (by dsimp [b]; omega) hbs (by omega) hus
    exact ⟨Finset.mem_range.mpr hh.1,hh.2⟩
  · intro v hv hvl
    exact hMX (Finset.mem_insert_of_mem (leaves_in_block h s v hbs (Finset.mem_range.mp hv) hvl))
  · change (highSet (Finset.range s) 0 (childDegree (Finset.range s) 0 (stemParent (2*h+2) s))).card=h
    rw [branch_count h s hbs,Finset.card_erase_of_mem (Finset.mem_range.mpr (by omega))]
    simp
#print axioms stem_parent_valid
#print axioms branch_count
#print axioms leaves_in_block
#print axioms explicit_parent_family
end
end LovaszBipartiteConstruction
