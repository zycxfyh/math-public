import UniformActualOptimum
namespace BlockIsolation.Variable
open Finset SimpleGraph
open scoped BigOperators ENat
variable {q : ℕ} {t s k : Fin q → ℕ}

abbrev V (t s k : Fin q → ℕ) := Σ x : Fin q, Fin (t x) ⊕ (Fin (s x) ⊕ Fin (k x))
def C (x : Fin q) (i : Fin (t x)) : V t s k := ⟨x,.inl i⟩
def S (x : Fin q) (i : Fin (s x)) : V t s k := ⟨x,.inr (.inl i)⟩
def Q (x : Fin q) (i : Fin (k x)) : V t s k := ⟨x,.inr (.inr i)⟩
def isC (u : V t s k) : Prop :=
  match u.2 with | .inl _ => True | .inr _ => False
def isS (u : V t s k) : Prop :=
  match u.2 with | .inr (.inl _) => True | _ => False
def adjRule (a b : V t s k) : Prop :=
  a≠b ∧ ((isC a ∧ isC b) ∨
    (a.1=b.1 ∧ ((¬isC a ∧ ¬isC b) ∨ (isC a ∧ isS b) ∨ (isS a ∧ isC b))))
def graph (t s k : Fin q → ℕ) : SimpleGraph (V t s k) where
  Adj := adjRule
  symm := by
    constructor
    intro a b h
    rcases h with ⟨hne,h⟩
    refine ⟨Ne.symm hne,?_⟩
    rcases h with h|⟨he,h⟩
    · exact Or.inl h.symm
    · exact Or.inr ⟨he.symm,by tauto⟩
  loopless := by constructor; intro a h; exact h.1 rfl

@[simp] theorem isC_C (x : Fin q) (i : Fin (t x)) : isC (C (s:=s) (k:=k) x i) := by trivial
@[simp] theorem not_isC_S (x : Fin q) (i : Fin (s x)) : ¬isC (S (t:=t) (k:=k) x i) := by simp [isC,S]
@[simp] theorem not_isC_Q (x : Fin q) (i : Fin (k x)) : ¬isC (Q (t:=t) (s:=s) x i) := by simp [isC,Q]
@[simp] theorem isS_S (x : Fin q) (i : Fin (s x)) : isS (S (t:=t) (k:=k) x i) := by trivial
@[simp] theorem not_isS_C (x : Fin q) (i : Fin (t x)) : ¬isS (C (s:=s) (k:=k) x i) := by simp [isS,C]
@[simp] theorem not_isS_Q (x : Fin q) (i : Fin (k x)) : ¬isS (Q (t:=t) (s:=s) x i) := by simp [isS,Q]
theorem adj_C_C {a b : V t s k} (ha : isC a) (hb : isC b) (hne : a≠b) : (graph t s k).Adj a b :=
  ⟨hne,Or.inl ⟨ha,hb⟩⟩
theorem adj_U_U {a b : V t s k} (ha : ¬isC a) (hb : ¬isC b) (he : a.1=b.1) (hne : a≠b) : (graph t s k).Adj a b :=
  ⟨hne,Or.inr ⟨he,Or.inl ⟨ha,hb⟩⟩⟩
theorem adj_C_S (x : Fin q) (i : Fin (t x)) (j : Fin (s x)) : (graph t s k).Adj (C x i) (S x j) := by
  exact ⟨by simp [C,S],Or.inr ⟨rfl,Or.inr (Or.inl ⟨isC_C x i,isS_S x j⟩)⟩⟩
theorem local_of_U {a b : V t s k} (ha : ¬isC a) (h : (graph t s k).Adj a b) : a.1=b.1 := by
  rcases h.2 with h|h
  · exact (ha h.1).elim
  · exact h.1
theorem private_adj_U (x : Fin q) (i : Fin (k x)) {u : V t s k}
    (h : (graph t s k).Adj (Q x i) u) : u.1=x ∧ ¬isC u := by
  refine ⟨(local_of_U (not_isC_Q x i) h).symm,?_⟩
  rcases h.2 with hc|⟨hl,hc⟩
  · exact ((not_isC_Q x i) hc.1).elim
  · rcases hc with hc|hc|hc
    · exact hc.2
    · exact ((not_isC_Q x i) hc.1).elim
    · exact ((not_isS_Q x i) hc.1).elim
theorem U_to_C_isS {a b:V t s k} (ha:¬isC a) (hb:isC b)(he:(graph t s k).Adj a b):isS a:=by
  rcases he.2 with ⟨hc,_⟩|⟨_,hc|hc|hc⟩
  · exact (ha hc).elim
  · exact (hc.2 hb).elim
  · exact (ha hc.1).elim
  · exact hc.1

def coreSet : Finset (V t s k) := Finset.univ.image (fun a : Σ x : Fin q, Fin (t x) => C a.1 a.2)
def groupC (x : Fin q) : Finset (V t s k) := Finset.univ.image (C x)
def supports (x : Fin q) : Finset (V t s k) := Finset.univ.image (S x)
def localU (x : Fin q) : Finset (V t s k) := Finset.univ.image (fun b : Fin (s x) ⊕ Fin (k x) => ⟨x,.inr b⟩)

theorem coreSet_card : (coreSet (t:=t) (s:=s) (k:=k)).card=∑ i,t i := by
  rw [coreSet,Finset.card_image_of_injective]
  · simp [Fintype.card_sigma]
  · intro a b he
    rcases a with ⟨a,i⟩
    rcases b with ⟨b,j⟩
    have hab : a=b := congrArg Sigma.fst he
    subst b
    simpa [C] using he

theorem groupC_card (x:Fin q):(groupC (t:=t) (s:=s) (k:=k) x).card=t x:=by
  rw [groupC,Finset.card_image_of_injective]
  · simp
  · intro i j he; simpa [C] using he
theorem supports_card (x:Fin q):(supports (t:=t) (s:=s) (k:=k) x).card=s x:=by
  rw [supports,Finset.card_image_of_injective]
  · simp
  · intro i j he; simpa [S] using he
theorem localU_card (x:Fin q):(localU (t:=t) (s:=s) (k:=k) x).card=s x+k x:=by
  rw [localU,Finset.card_image_of_injective]
  · simp
  · intro i j he; simpa using he

theorem core_mem {u : V t s k} : u∈coreSet ↔ isC u := by
  classical
  rcases u with ⟨x,a⟩; rcases a with i|b
  · constructor
    · intro; trivial
    · intro; exact Finset.mem_image.mpr ⟨⟨x,i⟩,Finset.mem_univ _,rfl⟩
  · constructor
    · intro h; obtain ⟨p,_,he⟩ := Finset.mem_image.mp h
      rcases p with ⟨y,j⟩
      have hh := congrArg (fun v:V t s k => isC v) he
      simp [isC,C] at hh
    · intro h; exact False.elim h
theorem groupC_mem (x:Fin q)(u:V t s k):u∈groupC x↔u.1=x∧isC u:=by
  classical
  constructor
  · intro h; obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp h; exact ⟨rfl,isC_C _ _⟩
  · rcases u with ⟨y,a⟩
    rintro ⟨rfl,h⟩
    rcases a with i|b
    · exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
    · exact False.elim h
theorem local_mem {u:V t s k}(x:Fin q):u∈localU x↔u.1=x∧¬isC u:=by
  classical
  constructor
  · intro h; obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp h; exact ⟨rfl,by simp [isC]⟩
  · rcases u with ⟨y,a⟩
    rintro ⟨rfl,h⟩
    rcases a with i|b
    · exact (h trivial).elim
    · exact Finset.mem_image.mpr ⟨b,Finset.mem_univ _,rfl⟩
theorem supports_mem (x:Fin q)(u:V t s k):u∈supports x↔u.1=x∧isS u:=by
  classical
  constructor
  · intro h; obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp h; exact ⟨rfl,isS_S _ _⟩
  · rcases u with ⟨y,a⟩; rintro ⟨rfl,h⟩
    rcases a with i|b
    · exact False.elim h
    · rcases b with i|j
      · exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
      · exact False.elim h
theorem local_clique (x:Fin q):(graph t s k).IsClique ((localU x:Finset (V t s k)):Set (V t s k)):=by
  intro a ha b hb hn
  obtain ⟨ha1,ha2⟩:=(local_mem x).mp ha
  obtain ⟨hb1,hb2⟩:=(local_mem x).mp hb
  exact adj_U_U ha2 hb2 (ha1.trans hb1.symm) hn

theorem order_eq : Fintype.card (V t s k)=variableGraphOrder t s k := by
  simp [V,Fintype.card_sigma,variableGraphOrder,Finset.sum_add_distrib, Nat.add_assoc]
#print axioms order_eq
#print axioms coreSet_card
#print axioms groupC_mem
#print axioms local_clique
end BlockIsolation.Variable

