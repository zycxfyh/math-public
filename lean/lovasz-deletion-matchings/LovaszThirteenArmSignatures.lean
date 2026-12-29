/- UNCOMPILED candidate. The three actual pairings of four fixed
labels, canonical core/arm isomorphisms, and necessity of equal pairing
under any root-fixing isomorphism. No whole-graph enumeration. -/
import LovaszThirteenArmNormalize
import Mathlib.Tactic.FinCases

namespace LovaszMin.ThirteenArmSignatures
open Classical ThirteenArms ThirteenArmCore ThirteenArmNormalize
open BipartiteBasis
noncomputable section

def pA (i : Fin 4) : Fin 4 :=
  if i=0 then 1 else if i=1 then 0 else if i=2 then 3 else 2
def pB (i : Fin 4) : Fin 4 :=
  if i=0 then 2 else if i=2 then 0 else if i=1 then 3 else 1
def pC (i : Fin 4) : Fin 4 :=
  if i=0 then 3 else if i=3 then 0 else if i=1 then 2 else 1

theorem pairing_three (m : Fin 4→Fin 4) (hi : Function.Involutive m) (hn : ∀ i,m i≠i) :
    m=pA ∨ m=pB ∨ m=pC := by
  have hex (x : Fin 4) (h : x≠0) : x=1 ∨ x=2 ∨ x=3 := by fin_cases x <;> simp_all
  rcases hex (m 0) (hn 0) with ha|hb|hc
  · have h10 : m 1=0 := by rw [←ha,hi]
    have h20 : m 2≠0 := fun he=>by have hh:=hi.injective (he.trans h10.symm); contradiction
    have h21 : m 2≠1 := fun he=>by have hh:=hi.injective (he.trans ha.symm); contradiction
    have h23 : m 2=3 := by have hh:=hn 2; have he:=hex (m 2) h20; aesop
    have h32 : m 3=2 := by rw [←h23,hi]
    exact Or.inl (by funext i; fin_cases i <;> simp [pA,ha,h10,h23,h32])
  · have h20 : m 2=0 := by rw [←hb,hi]
    have h10 : m 1≠0 := fun he=>by have hh:=hi.injective (he.trans h20.symm); contradiction
    have h12 : m 1≠2 := fun he=>by have hh:=hi.injective (he.trans hb.symm); contradiction
    have h13 : m 1=3 := by have hh:=hn 1; have he:=hex (m 1) h10; aesop
    have h31 : m 3=1 := by rw [←h13,hi]
    exact Or.inr (Or.inl (by funext i; fin_cases i <;> simp [pB,hb,h20,h13,h31]))
  · have h30 : m 3=0 := by rw [←hc,hi]
    have h10 : m 1≠0 := fun he=>by have hh:=hi.injective (he.trans h30.symm); contradiction
    have h13 : m 1≠3 := fun he=>by have hh:=hi.injective (he.trans hc.symm); contradiction
    have h12 : m 1=2 := by have hh:=hn 1; have he:=hex (m 1) h10; aesop
    have h21 : m 2=1 := by rw [←h12,hi]
    exact Or.inr (Or.inr (by funext i; fin_cases i <;> simp [pC,hc,h30,h12,h21]))

abbrev Pairing := {m : Fin 4→Fin 4 // Function.Involutive m ∧ ∀ i,m i≠i}
def pairingA : Pairing := ⟨pA,by intro i; fin_cases i <;> rfl,by intro i; fin_cases i <;> decide⟩
def pairingB : Pairing := ⟨pB,by intro i; fin_cases i <;> rfl,by intro i; fin_cases i <;> decide⟩
def pairingC : Pairing := ⟨pC,by intro i; fin_cases i <;> rfl,by intro i; fin_cases i <;> decide⟩
def pairingEquiv : Fin 3 ≃ Pairing := by
  let f (i : Fin 3) := if i=0 then pairingA else if i=1 then pairingB else pairingC
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro i j he
    have hh := congrArg (fun p : Pairing=>p.val 0) he
    fin_cases i <;> fin_cases j <;> (first | rfl | exfalso; simpa [f,pairingA,pairingB,pairingC,pA,pB,pC] using hh)
  · rintro ⟨m,hi,hn⟩
    rcases pairing_three m hi hn with rfl|rfl|rfl
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩

theorem pairing_count : Fintype.card Pairing=3 := by
  rw [←Fintype.card_congr pairingEquiv,Fintype.card_fin]

/-- The core has a center none, and four distinctly labeled outer
vertices some i, with exactly the pairing edges between them. -/
def canonicalCore (m : Pairing) : SimpleGraph (Option (Fin 4)) where
  Adj a b := match a,b with
    | none,none=>False
    | none,some _=>True
    | some _,none=>True
    | some i,some j=>j=m.val i
  symm := by
    constructor
    rintro (_|i) (_|j) h
    · exact h
    · exact h
    · exact h
    · exact ((congrArg m.val h).trans (m.property.1 i)).symm
  loopless := by
    constructor
    rintro (_|i) h
    · exact h
    · exact m.property.2 i h.symm

def canonical (m : Pairing) : SimpleGraph (ArmV (Option (Fin 4))) :=
  armGraph (canonicalCore m) some

def coreEquiv {C : Type*} [Fintype C] (attach : Fin 4→C) (h : C)
    (hn : Fintype.card C=5) (hi : Function.Injective attach) (hne : ∀ i,attach i≠h) :
    Option (Fin 4) ≃ C := by
  let f : Option (Fin 4) → C := fun x=>match x with | none=>h | some i=>attach i
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · rintro (_|i) (_|j) he
    · rfl
    · exact False.elim (hne j he.symm)
    · exact False.elim (hne i he)
    · exact congrArg some (hi he)
  · intro v
    let X := Finset.univ.image attach
    have hc : X.card=4 := by simp [X,Finset.card_image_of_injective _ hi]
    have hh : h∉X := by
      intro he
      obtain ⟨i,_,he⟩ := Finset.mem_image.mp he
      exact hne i he
    have he : insert h X=Finset.univ := Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by
      rw [Finset.card_univ,hn,Finset.card_insert_of_notMem hh,hc])
    have hv : v∈insert h X := by rw [he]; exact Finset.mem_univ _
    rcases Finset.mem_insert.mp hv with rfl|hv
    · exact ⟨none,rfl⟩
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hv
      exact ⟨some i,rfl⟩

def coreIso {C : Type*} [Fintype C] (K : SimpleGraph C) (attach : Fin 4→C) (h : C)
    (hn : Fintype.card C=5) (hi : Function.Injective attach) (hne : ∀ i,attach i≠h)
    (hcenter : ∀ v,K.Adj h v↔v≠h) (m : Pairing)
    (hedge : ∀ i j,K.Adj (attach i) (attach j)↔j=m.val i) :
    canonicalCore m ≃g K where
  toEquiv := coreEquiv attach h hn hi hne
  map_rel_iff' := by
    rintro (_|i) (_|j)
    · change K.Adj h h↔False; simp
    · change K.Adj h (attach j)↔True; simp [hcenter,hne]
    · change K.Adj (attach i) h↔True; rw [K.adj_comm]; simp [hcenter,hne]
    · exact hedge i j

def armCongr {C D : Type*} {K : SimpleGraph C} {L : SimpleGraph D}
    {attach : Fin 4→C} {attach' : Fin 4→D} (e : K≃g L) (hr : ∀ i,e (attach i)=attach' i) :
    armGraph K attach≃g armGraph L attach' where
  toEquiv := Equiv.sumCongr e.toEquiv (Equiv.refl _)
  map_rel_iff' := by
    rintro (x|⟨i,b⟩) (y|⟨j,c⟩)
    · exact e.map_adj_iff
    · change (c=false ∧ e x=attach' j) ↔ (c=false ∧ x=attach j)
      rw [←hr,e.injective.eq_iff]
    · change (b=false ∧ e y=attach' i) ↔ (b=false ∧ y=attach i)
      rw [←hr,e.injective.eq_iff]
    · rfl

/-- No root-label-preserving graph isomorphism can identify distinct
canonical pairings: the midpoint and then attachment are uniquely
determined by a marked root. -/
theorem canonical_signature_unique (m n : Pairing)
    (e : canonical m ≃g canonical n) (hr : ∀ i,e (leaf i)=leaf i) : m=n := by
  have hmid (i : Fin 4) : e (mid i)=mid i := by
    have he : (canonical m).Adj (leaf i) (mid i) := (arm_leaf_adj _ _ i _).mpr rfl
    have hh := e.map_adj_iff.mpr he
    rw [hr] at hh
    exact (arm_leaf_adj _ _ i _).mp hh
  have hatt (i : Fin 4) : e (.inl (some i))=.inl (some i) := by
    have he : (canonical m).Adj (mid i) (.inl (some i)) := (arm_mid_adj _ _ i _).mpr (Or.inr rfl)
    have hh := e.map_adj_iff.mpr he
    rw [hmid] at hh
    rcases (arm_mid_adj _ _ i _).mp hh with hh|hh
    · have he' := e.injective (hh.trans (hr i).symm)
      simp [leaf] at he'
    · exact hh
  apply Subtype.ext
  funext i
  have he : (canonical m).Adj (.inl (some i)) (.inl (some (m.val i))) := rfl
  have hh := e.map_adj_iff.mpr he
  rw [hatt,hatt] at hh
  exact hh

/-- Canonical representation from the full original restricted theorem
and uniqueness among canonical fixed-root representations. -/
theorem original_has_unique_signature {V : Type*} [Fintype V] (G : SimpleGraph V)
    (root mate : Fin 4→V) (hn : Fintype.card V=13) (hi : Function.Injective root)
    (hl : ∀ i,Leaf G (root i) (mate i)) (hm : ∀ i,nativeDegree G (mate i)=2)
    (ha : ∀ i,NativePerfect G {root i})
    (hmin : ∀ a b,G.Adj a b→∃ i,¬NativePerfect (nativeRemove G a b) {root i})
    (hh : 4 < (Finset.univ.filter fun v=>3≤nativeDegree G v).card) :
    ∃! m : Pairing, ∃ e : canonical m ≃g G,∀ i,e (leaf i)=root i := by
  obtain ⟨attach,e,hr,h,m,hai,hne,hcenter,hinv,hnf,hedge⟩ := original_arm_bowtie G root mate hn hi hl hm ha hmin hh
  let p : Pairing := ⟨m,hinv,hnf⟩
  let K := coreGraph G root mate
  have hc : Fintype.card (Core root mate)=5 := by
    have he := Fintype.card_congr e.toEquiv
    rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,hn] at he
    omega
  let f := coreIso K attach h hc hai hne hcenter p hedge
  let g : canonical p ≃g G := (armCongr f (fun _=>rfl)).trans e
  have hg : ∀ i,g (leaf i)=root i := fun i=>(hr i).1
  refine ⟨p,⟨g,hg⟩,?_⟩
  rintro q ⟨k,hk⟩
  exact canonical_signature_unique q p (k.trans g.symm) (by
    intro i
    change g.symm (k (leaf i))=leaf i
    rw [hk,←hg]
    simp)

end
end LovaszMin.ThirteenArmSignatures