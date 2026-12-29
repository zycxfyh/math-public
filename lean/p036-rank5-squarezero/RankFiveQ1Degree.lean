import RankFiveQ1NormalizeWords
import RankFiveSharpThreeDegree

noncomputable section
namespace RankFiveQ1Degree
open RankFiveQ1DoubleWord RankFiveBlockModel MvPolynomial
open RankFivePlenaryDegree
variable {K W:Type*} [Field K] [AddCommGroup W] [Module K W]
variable {n:ℕ}

/-- Actual polynomial times actual word applied to a seed vector.
Grouping degree by A-count permits a compact all-iterate proof,
without introducing a runtime search or requiring positive signs. -/
structure Term (K W:Type*) [Field K] (n:ℕ) where
  poly : P K 1 n
  letters : List Bool
  seed : W

def good (t:Term K W n) : Prop :=
  t.letters.count true≤5 ∧ t.poly.totalDegree≤2+t.letters.count true
def valueTerm (A B:Module.End K W) (u:K) (w:Fin n→K) (t:Term K W n):W :=
  eval (Sum.elim (fun _=>u) w) t.poly • word A B t.letters t.seed
def valueTerms (A B:Module.End K W) (u:K) (w:Fin n→K) (ts:List (Term K W n)):W :=
  (ts.map (valueTerm A B u w)).sum

def promoteB (t:Term K W n):Term K W n :=
  ⟨C 2*t.poly,false::t.letters,t.seed⟩
def promoteA (x:P K 1 n) (t:Term K W n):Term K W n :=
  ⟨C 2*x*t.poly,true::t.letters,t.seed⟩
def expand (x:P K 1 n):List (Term K W n)→List (Term K W n)
  | []=>[]
  | t::ts=>[promoteB t]++
      (if t.letters.count true<5 then [promoteA x t] else [])++expand x ts

theorem promoteB_good (t:Term K W n) (ht:good t) : good (promoteB t) := by
  obtain ⟨h1,h2⟩:=ht
  exact ⟨by simpa [promoteB] using h1,by simpa [promoteB] using deg_const_mul_le (2:K) h2⟩
theorem promoteA_good (x:P K 1 n) (hx:x.totalDegree≤1) (t:Term K W n)
    (ht:good t) (hc:t.letters.count true<5) : good (promoteA x t) := by
  obtain ⟨h1,h2⟩:=ht
  constructor
  · simp [promoteA]; omega
  · have hh:=deg_const_two_mul_le (2:K) hx h2
    simpa [promoteA,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hh

theorem expand_good (x:P K 1 n) (hx:x.totalDegree≤1)
    (ts:List (Term K W n)) (ht:∀t∈ts,good t) :
    ∀t∈expand x ts,good t := by
  induction ts with
  | nil => simp [expand]
  | cons a ts ih =>
    have ha:good a:=ht _ (by simp)
    have hts:∀t∈ts,good t:=fun t hm=>ht t (by simp [hm])
    intro t hm
    by_cases hc:a.letters.count true<5
    · simp [expand,hc] at hm
      rcases hm with rfl|rfl|hm
      · exact promoteB_good _ ha
      · exact promoteA_good _ hx _ ha hc
      · exact ih hts _ hm
    · simp [expand,hc] at hm
      rcases hm with rfl|hm
      · exact promoteB_good _ ha
      · exact ih hts _ hm

/-- Actual word vanishing justifies dropping promotion from the
five-A stratum. All remaining terms evaluate to the true linear
part 2B+2xA of the plenary step. -/
theorem expand_value (A B:Module.End K W)
    (kill:∀l:List Bool,6≤l.count true→∀z:W,word A B l z=0)
    (x:P K 1 n) (u:K) (w:Fin n→K) (ts:List (Term K W n)) :
    valueTerms A B u w (expand x ts)=
      let y:=valueTerms A B u w ts
      (2:K) • B y+(2*eval (Sum.elim (fun _=>u) w) x) • A y := by
  induction ts with
  | nil => simp [expand,valueTerms]
  | cons a ts ih =>
    by_cases hc:a.letters.count true<5
    · simp [expand,hc,valueTerms,valueTerm,promoteB,promoteA,word,letter,Module.End.mul_apply] at ih ⊢
      rw [ih]
      simp [map_add,map_smul,smul_add,smul_smul] <;> module
    · have hcnt:6≤(true::a.letters).count true:=by
        have hh:(true::a.letters).count true=a.letters.count true+1:=by simp
        rw [hh]
        omega
      have hz:A (word A B a.letters a.seed)=0:=kill (true::a.letters) hcnt a.seed
      simp [expand,hc,valueTerms,valueTerm,promoteB,word,letter,Module.End.mul_apply] at ih ⊢
      rw [ih]
      simp [map_add,map_smul,hz,smul_add,smul_smul] <;> module

def sourceTerms (d0 v w:W) (x:P K 1 n):List (Term K W n) :=
  [⟨1,[],d0⟩,⟨C 2*x,[],v⟩,⟨x^2,[],w⟩]
def xpoly (a ε:K) : ℕ→P K 1 n
  | 0=>X (Sum.inl 0)
  | k+1=>C a+C (2*ε)*xpoly a ε k

def initialTerms (b:Module.Basis (Fin n) K W) : List (Term K W n) :=
  List.ofFn (fun i=>⟨X (Sum.inr i),[],b i⟩)
def terms (b:Module.Basis (Fin n) K W) (a ε:K) (d0 v w:W) : ℕ→List (Term K W n)
  | 0=>initialTerms b
  | k+1=>sourceTerms d0 v w (xpoly a ε k)++expand (xpoly a ε k) (terms b a ε d0 v w k)

theorem xpoly_bound (a ε:K) (k:ℕ) : (xpoly (K:=K) (n:=n) a ε k).totalDegree≤1 := by
  induction k with
  | zero => simp [xpoly]
  | succ k ih => exact deg_add_le (by simp) (deg_const_mul_le (2*ε) ih)
theorem source_good (d0 v w:W) (x:P K 1 n) (hx:x.totalDegree≤1) :
    ∀t∈sourceTerms d0 v w x,good t := by
  intro t ht
  simp [sourceTerms] at ht
  rcases ht with rfl|rfl|rfl
  · simp [good]
  · exact ⟨by simp,by simpa using deg_const_mul_le (2:K) (hx.trans (by decide))⟩
  · exact ⟨by simp,by simpa [pow_two] using (totalDegree_mul x x).trans (Nat.add_le_add hx hx)⟩

theorem terms_good (b:Module.Basis (Fin n) K W) (a ε:K) (d0 v w:W) (k:ℕ) :
    ∀t∈terms b a ε d0 v w k,good t := by
  induction k with
  | zero =>
    intro t ht
    simp [terms,initialTerms,List.mem_ofFn] at ht
    obtain ⟨i,rfl⟩:=ht
    simp [good]
  | succ k ih =>
    intro t ht
    rw [terms,List.mem_append] at ht
    exact ht.elim (source_good _ _ _ _ (xpoly_bound a ε _) _)
      (expand_good _ (xpoly_bound a ε _) _ ih _)

def coord (A B:Module.End K W) (b:Module.Basis (Fin n) K W)
    (ts:List (Term K W n)) (i:Fin n):P K 1 n :=
    (ts.map (fun t=>C (b.repr (word A B t.letters t.seed) i)*t.poly)).sum
theorem coord_bound (A B:Module.End K W) (b:Module.Basis (Fin n) K W)
    (ts:List (Term K W n)) (h:∀t∈ts,good t) (i:Fin n) : (coord A B b ts i).totalDegree≤7 := by
  induction ts with
  | nil => simp [coord]
  | cons t ts ih =>
    have ht:=h t (by simp)
    have hs:=ih (fun a ha=>h a (by simp [ha]))
    change (C (b.repr (word A B t.letters t.seed) i)*t.poly+coord A B b ts i).totalDegree≤7
    have hc:=ht.1
    exact deg_add_le (deg_const_mul_le _ (ht.2.trans (by omega))) hs
theorem coord_eval (A B:Module.End K W) (b:Module.Basis (Fin n) K W)
    (ts:List (Term K W n)) (u:K) (w:Fin n→K) (i:Fin n) :
    eval (Sum.elim (fun _=>u) w) (coord A B b ts i)=b.repr (valueTerms A B u w ts) i := by
  induction ts with
  | nil => simp [coord,valueTerms]
  | cons t ts ih =>
    change eval _ (C (b.repr (word A B t.letters t.seed) i)*t.poly+coord A B b ts i)=_
    simp [valueTerms,valueTerm,map_add,map_smul,ih,Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul] <;> ring

/-- Degree bound paired with the true polynomial evaluation of the
normalized plenary recurrence. -/
theorem every_iterate_bound (A B:Module.End K W) (b:Module.Basis (Fin n) K W) (a ε:K) (d0 v w:W) (k:ℕ) :
    (xpoly (K:=K) (n:=n) a ε k).totalDegree≤7 ∧
    ∀i,(coord A B b (terms b a ε d0 v w k) i).totalDegree≤7 :=
  ⟨(xpoly_bound a ε k).trans (by decide),fun i=>coord_bound A B b _ (terms_good b a ε d0 v w k) i⟩

#print axioms expand_value
#print axioms coord_eval
#print axioms every_iterate_bound
end RankFiveQ1Degree
