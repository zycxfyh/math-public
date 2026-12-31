/- UNCOMPILED. Elementary two- and three-color Ramsey cap and exact clone lemma. -/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FinCases

namespace IARChung50
abbrev Col := Fin 4
def Symm {V : Type} (C : V → V → Col) : Prop := ∀ u v, C u v = C v u
def NoMono {V : Type} (C : V → V → Col) : Prop :=
  ∀ u v w, u ≠ v → u ≠ w → v ≠ w → ¬ (C u v = C u w ∧ C u v = C v w)
def Omit {V : Type} (C : V → V → Col) (S : Finset V) (m : Col) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, u ≠ v → C u v ≠ m
def nbr {V : Type} [DecidableEq V] (C : V → V → Col) (S : Finset V) (v : V)
    (c : Col) : Finset V := S.filter (fun w => w ≠ v ∧ C v w = c)
theorem mem_nbr {V : Type} [DecidableEq V] {C : V → V → Col} {S : Finset V}
    {v w : V} {c : Col} : w ∈ nbr C S v c ↔ w ∈ S ∧ w ≠ v ∧ C v w = c := by
  simp [nbr]
theorem three_members {V : Type} [DecidableEq V] (S : Finset V) (h : 3 ≤ S.card) :
    ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
  have h1 := Finset.card_erase_of_mem ha
  obtain ⟨b,hb⟩ := Finset.card_pos.mp (show 0 < (S.erase a).card by omega)
  have h2 := Finset.card_erase_of_mem hb
  obtain ⟨c,hc⟩ := Finset.card_pos.mp (show 0 < ((S.erase a).erase b).card by omega)
  have hb' := Finset.mem_erase.mp hb
  have hc' := Finset.mem_erase.mp hc
  have hc'' := Finset.mem_erase.mp hc'.2
  exact ⟨a,ha,b,hb'.2,c,hc''.2,Ne.symm hb'.1,Ne.symm hc''.1,Ne.symm hc'.1⟩

theorem two_neigh_le_two {V : Type} [DecidableEq V] {C : V → V → Col} (good : NoMono C)
    (S : Finset V) (v : V) (a b : Col)
    (two : ∀ u ∈ S, ∀ w ∈ S, u ≠ w → C u w = a ∨ C u w = b) :
    (nbr C S v a).card ≤ 2 := by
  by_contra hn
  obtain ⟨x,hx,y,hy,z,hz,hxy,hxz,hyz⟩ := three_members (nbr C S v a) (by omega)
  obtain ⟨hxS,hxv,hxa⟩ := mem_nbr.mp hx
  obtain ⟨hyS,hyv,hya⟩ := mem_nbr.mp hy
  obtain ⟨hzS,hzv,hza⟩ := mem_nbr.mp hz
  have exy : C x y = b := by
    rcases two x hxS y hyS hxy with eq|eq
    · exact False.elim (good v x y (Ne.symm hxv) (Ne.symm hyv) hxy
        ⟨hxa.trans hya.symm,hxa.trans eq.symm⟩)
    · exact eq
  have exz : C x z = b := by
    rcases two x hxS z hzS hxz with eq|eq
    · exact False.elim (good v x z (Ne.symm hxv) (Ne.symm hzv) hxz
        ⟨hxa.trans hza.symm,hxa.trans eq.symm⟩)
    · exact eq
  have eyz : C y z = b := by
    rcases two y hyS z hzS hyz with eq|eq
    · exact False.elim (good v y z (Ne.symm hyv) (Ne.symm hzv) hyz
        ⟨hya.trans hza.symm,hya.trans eq.symm⟩)
    · exact eq
  exact good x y z hxy hxz hyz ⟨exy.trans exz.symm,exy.trans eyz.symm⟩

theorem two_cap {V : Type} [DecidableEq V] {C : V → V → Col} (good : NoMono C)
    (S : Finset V) (a b : Col)
    (two : ∀ u ∈ S, ∀ w ∈ S, u ≠ w → C u w = a ∨ C u w = b) : S.card ≤ 5 := by
  by_contra hn
  obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
  have hA := two_neigh_le_two good S v a b two
  have hB := two_neigh_le_two good S v b a (fun u hu w hw h => (two u hu w hw h).symm)
  have sub : S.erase v ⊆ nbr C S v a ∪ nbr C S v b := by
    intro w hw
    obtain ⟨hwv,hwS⟩ := Finset.mem_erase.mp hw
    rcases two v hv w hwS (Ne.symm hwv) with e|e
    · exact Finset.mem_union_left _ (mem_nbr.mpr ⟨hwS,hwv,e⟩)
    · exact Finset.mem_union_right _ (mem_nbr.mpr ⟨hwS,hwv,e⟩)
  have h := Finset.card_le_card sub
  have hb := Finset.card_union_le (nbr C S v a) (nbr C S v b)
  rw [Finset.card_erase_of_mem hv] at h
  omega

theorem other_two : ∀ m t : Col, t ≠ m → ∃ a b : Col, a ≠ m ∧ b ≠ m ∧
    ∀ c : Col, c ≠ m → c ≠ t → c = a ∨ c = b := by decide +kernel
theorem other_one : ∀ m : Col, ∃ t : Col, t ≠ m := by decide +kernel

theorem neighbor_le_five {V : Type} [DecidableEq V] {C : V → V → Col} (good : NoMono C)
    (S : Finset V) (v : V) (m t : Col) (homit : Omit C S m) (ht : t ≠ m) :
    (nbr C S v t).card ≤ 5 := by
  obtain ⟨a,b,_,_,all⟩ := other_two m t ht
  apply two_cap good (nbr C S v t) a b
  intro x hx y hy hxy
  obtain ⟨hxS,hxv,hxt⟩ := mem_nbr.mp hx
  obtain ⟨hyS,hyv,hyt⟩ := mem_nbr.mp hy
  apply all _ (homit x hxS y hyS hxy)
  intro eq
  exact good v x y (Ne.symm hxv) (Ne.symm hyv) hxy ⟨hxt.trans hyt.symm,hxt.trans eq.symm⟩

theorem three_cover {V : Type} [DecidableEq V] {C : V → V → Col} {S : Finset V} {v : V}
    {m t a b : Col} (hv : v ∈ S) (homit : Omit C S m)
    (all : ∀ c : Col, c ≠ m → c ≠ t → c = a ∨ c = b) :
    S.erase v ⊆ (nbr C S v t ∪ nbr C S v a) ∪ nbr C S v b := by
  intro w hw
  obtain ⟨hwv,hwS⟩ := Finset.mem_erase.mp hw
  by_cases e : C v w = t
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ (mem_nbr.mpr ⟨hwS,hwv,e⟩))
  · rcases all _ (homit v hv w hwS (Ne.symm hwv)) e with ha|hb
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (mem_nbr.mpr ⟨hwS,hwv,ha⟩))
    · exact Finset.mem_union_right _ (mem_nbr.mpr ⟨hwS,hwv,hb⟩)
theorem three_card_ineq {V : Type} [DecidableEq V] {C : V → V → Col} {S : Finset V}
    {v : V} {m t a b : Col} (hv : v ∈ S) (homit : Omit C S m)
    (all : ∀ c : Col, c ≠ m → c ≠ t → c = a ∨ c = b) :
    S.card - 1 ≤ (nbr C S v t).card + (nbr C S v a).card + (nbr C S v b).card := by
  have h := Finset.card_le_card (three_cover (t:=t) (a:=a) (b:=b) hv homit all)
  have h1 := Finset.card_union_le (nbr C S v t) (nbr C S v a)
  have h2 := Finset.card_union_le (nbr C S v t ∪ nbr C S v a) (nbr C S v b)
  rw [Finset.card_erase_of_mem hv] at h
  omega

theorem regular_five {V : Type} [DecidableEq V] {C : V → V → Col} (good : NoMono C)
    {S : Finset V} {v : V} {m t : Col} (hS : S.card = 16) (hv : v ∈ S)
    (homit : Omit C S m) (ht : t ≠ m) : (nbr C S v t).card = 5 := by
  obtain ⟨a,b,ha,hb,all⟩ := other_two m t ht
  have h := three_card_ineq (t:=t) (a:=a) (b:=b) hv homit all
  have hf := neighbor_le_five good S v m t homit ht
  have hA := neighbor_le_five good S v m a homit ha
  have hB := neighbor_le_five good S v m b homit hb
  omega

theorem three_cap {V : Type} [DecidableEq V] {C : V → V → Col} (good : NoMono C)
    (S : Finset V) (m : Col) (homit : Omit C S m) : S.card ≤ 16 := by
  by_contra hn
  obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
  obtain ⟨t,ht⟩ := other_one m
  obtain ⟨a,b,ha,hb,all⟩ := other_two m t ht
  have h := three_card_ineq (t:=t) (a:=a) (b:=b) hv homit all
  have hf := neighbor_le_five good S v m t homit ht
  have hA := neighbor_le_five good S v m a homit ha
  have hB := neighbor_le_five good S v m b homit hb
  omega

theorem omit_insert {V : Type} [DecidableEq V] {C : V → V → Col} (sym : Symm C)
    {S : Finset V} {m : Col} {z : V}
    (homit : Omit C S m) (h : ∀ w ∈ S, C z w ≠ m) : Omit C (insert z S) m := by
  intro u hu v hv ne
  rcases Finset.mem_insert.mp hu with e|hu
  · subst u
    rcases Finset.mem_insert.mp hv with e|hv
    · exact False.elim (ne e.symm)
    · exact h v hv
  · rcases Finset.mem_insert.mp hv with e|hv
    · subst v
      rw [sym u z]
      exact h u hu
    · exact homit u hu v hv ne

theorem forced_missing {V : Type} [DecidableEq V] {C : V → V → Col} (sym : Symm C)
    (good : NoMono C) {S : Finset V} {z : V} {m : Col} (hS : S.card = 16)
    (hz : z ∉ S) (homit : Omit C S m) : ∃ w ∈ S, C z w = m := by
  by_contra hn
  have h : ∀ w ∈ S, C z w ≠ m := fun w hw he => hn ⟨w,hw,he⟩
  have hc := three_cap good (insert z S) m (omit_insert sym homit h)
  rw [Finset.card_insert_of_notMem hz,hS] at hc
  omega

theorem nbr_insert_card {V : Type} [DecidableEq V] {C : V → V → Col} {S : Finset V}
    {x w : V} {c : Col} (hx : x ∉ S) :
    (nbr C (insert x S) w c).card =
      (nbr C S w c).card + (if x ≠ w ∧ C w x = c then 1 else 0) := by
  have hnot : x ∉ nbr C S w c := fun hm => hx (mem_nbr.mp hm).1
  by_cases h : x ≠ w ∧ C w x = c
  · have eq : nbr C (insert x S) w c = insert x (nbr C S w c) := by
      ext y
      simp only [mem_nbr,Finset.mem_insert]
      constructor
      · rintro ⟨rfl|hy,h1,h2⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hy,h1,h2⟩
      · rintro (rfl|⟨hy,h1,h2⟩)
        · exact ⟨Or.inl rfl,h.1,h.2⟩
        · exact ⟨Or.inr hy,h1,h2⟩
    rw [eq,Finset.card_insert_of_notMem hnot,if_pos h]
  · have eq : nbr C (insert x S) w c = nbr C S w c := by
      ext y
      simp only [mem_nbr,Finset.mem_insert]
      constructor
      · rintro ⟨rfl|hy,h1,h2⟩
        · exact False.elim (h ⟨h1,h2⟩)
        · exact ⟨hy,h1,h2⟩
      · rintro ⟨hy,h1,h2⟩
        exact ⟨Or.inr hy,h1,h2⟩
    rw [eq,if_neg h,Nat.add_zero]

theorem clone_block {V : Type} [DecidableEq V] {C : V → V → Col} (sym : Symm C)
    (good : NoMono C) {S : Finset V} {v z : V} {m : Col}
    (hS : S.card = 16) (hv : v ∈ S) (hz : z ∉ S) (homit : Omit C S m)
    (only : ∀ w ∈ S, w ≠ v → C z w ≠ m) :
    ∀ w ∈ S, w ≠ v → C z w = C v w := by
  intro w hw hwv
  let T := S.erase v
  have hwT : w ∈ T := Finset.mem_erase.mpr ⟨hwv,hw⟩
  have hvT : v ∉ T := by simp [T]
  have hzT : z ∉ T := fun h => hz (Finset.mem_erase.mp h).2
  have hzW : z ≠ w := fun h => hz (h.symm ▸ hw)
  have hc : C w v ≠ m := homit w hw v hv hwv
  have hT : T.card = 15 := by simp [T,Finset.card_erase_of_mem hv,hS]
  have hT' : (insert z T).card = 16 := by rw [Finset.card_insert_of_notMem hzT,hT]
  have omitT : Omit C T m := fun a ha b hb ne => homit a (Finset.mem_erase.mp ha).2 b (Finset.mem_erase.mp hb).2 ne
  have omitT' : Omit C (insert z T) m := omit_insert sym omitT
    (fun a ha => only a (Finset.mem_erase.mp ha).2 (Finset.mem_erase.mp ha).1)
  have old := regular_five good hS hw homit hc
  have new := regular_five good hT' (Finset.mem_insert_of_mem hwT) omitT' hc
  have hIns : insert v T = S := Finset.insert_erase hv
  have eqOld := nbr_insert_card (C:=C) (w:=w) (c:=C w v) hvT
  rw [hIns,if_pos ⟨Ne.symm hwv,rfl⟩] at eqOld
  have eqNew := nbr_insert_card (C:=C) (w:=w) (c:=C w v) hzT
  have hzcol : C w z = C w v := by
    by_contra h
    rw [if_neg (fun hh => h hh.2),Nat.add_zero] at eqNew
    omega
  rw [sym z w,sym v w]
  exact hzcol
end IARChung50
