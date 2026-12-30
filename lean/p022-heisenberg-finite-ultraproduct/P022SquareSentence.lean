/- Candidate only; using genuine pinned Mathlib first-order syntax and semantics. -/
import P022SquareObstruction
import Mathlib.ModelTheory.Ultraproducts
namespace P022
open FirstOrder FirstOrder.Language
open scoped FirstOrder Filter

inductive GroupFn : ℕ → Type
  | one : GroupFn 0
  | inv : GroupFn 1
  | mul : GroupFn 2

def groupLanguage : FirstOrder.Language := ⟨GroupFn,fun _=>Empty⟩

instance groupStructure (G : Type*) [Group G] : groupLanguage.Structure G where
  funMap := fun {_} f xs => match f with
    | .one => 1
    | .inv => (xs 0)⁻¹
    | .mul => xs 0 * xs 1
  RelMap := fun {_} r => Empty.elim r

abbrev T (n : ℕ) := groupLanguage.Term (Empty ⊕ Fin n)
abbrev F (n : ℕ) := groupLanguage.BoundedFormula Empty n

def tv {n} (i : Fin n) : T n := .var (.inr i)
def oneT {n} : T n := .func GroupFn.one Fin.elim0
def invT {n} (x : T n) : T n := .func GroupFn.inv ![x]
def mulT {n} (x y : T n) : T n := .func GroupFn.mul ![x,y]
def commT {n} (a b : Fin n) : T n :=
  mulT (mulT (mulT (tv a) (tv b)) (invT (tv a))) (invT (tv b))

section Realize
variable {G : Type*} [Group G]
variable {n : ℕ} (v : Empty → G) (xs : Fin n → G)

@[simp] theorem tv_realize (i : Fin n) :
    (tv i).realize (Sum.elim v xs)=xs i := rfl
@[simp] theorem oneT_realize :
    (oneT : T n).realize (Sum.elim v xs)=1 := rfl
@[simp] theorem invT_realize (t : T n) :
    (invT t).realize (Sum.elim v xs)=((t.realize (Sum.elim v xs))⁻¹) := rfl
@[simp] theorem mulT_realize (t s : T n) :
    (mulT t s).realize (Sum.elim v xs)=t.realize (Sum.elim v xs)*s.realize (Sum.elim v xs) := rfl
@[simp] theorem commT_realize (i j : Fin n) :
    (commT i j).realize (Sum.elim v xs)=gcom (xs i) (xs j) := by
  simp [commT,gcom]
end Realize

def eqF {n} (x y : T n) : F n := .equal x y

@[simp] theorem eqF_realize {G : Type*} [Group G] {n} (v : Empty → G)
    (xs : Fin n → G) (x y : T n) :
    (eqF x y).Realize v xs ↔ x.realize (Sum.elim v xs)=y.realize (Sum.elim v xs) := Iff.rfl

/-- The square graph has two new existential variables; all old levels are
transported by castSucc twice, with no free-variable capture. -/
def sqF {n} (u v z t : Fin n) : F n :=
  let u' := u.castSucc.castSucc
  let v' := v.castSucc.castSucc
  let z' := z.castSucc.castSucc
  let t' := t.castSucc.castSucc
  let x := (Fin.last n).castSucc
  let y := Fin.last (n+1)
  (((eqF (commT x u') oneT ⊓ eqF (commT y v') oneT) ⊓
    eqF (commT x v') (tv z')) ⊓ eqF (commT u' y) (tv z') ⊓
    eqF (commT x y) (tv t')).ex.ex

@[simp] theorem sqF_realize {G : Type*} [Group G] {n} (p : Empty → G)
    (xs : Fin n → G) (u v z t : Fin n) :
    (sqF u v z t).Realize p xs ↔ sqRel (xs u) (xs v) (xs z) (xs t) := by
  simp [sqF,sqRel,productRel,and_assoc]

def squareF {n} (u v z : Fin n) : F n :=
  (sqF u.castSucc v.castSucc (Fin.last n) z.castSucc).ex

@[simp] theorem squareF_realize {G : Type*} [Group G] {n} (p : Empty → G)
    (xs : Fin n → G) (u v z : Fin n) :
    (squareF u v z).Realize p xs ↔ squareSet (xs u) (xs v) (xs z) := by
  simp [squareF,squareSet]

def totalF {n} (u v : Fin n) : F n :=
  ((squareF u.castSucc v.castSucc (Fin.last n)).imp
    ((squareF u.castSucc.castSucc v.castSucc.castSucc (Fin.last (n+1))) ⊓
     sqF u.castSucc.castSucc v.castSucc.castSucc
       (Fin.last n).castSucc (Fin.last (n+1))).ex).all

def functionalF {n} (u v : Fin n) : F n :=
  let u' := u.castSucc.castSucc.castSucc
  let v' := v.castSucc.castSucc.castSucc
  let x := (Fin.last n).castSucc.castSucc
  let y := (Fin.last (n+1)).castSucc
  let z := Fin.last (n+2)
  ((squareF u' v' x ⊓ squareF u' v' y ⊓ squareF u' v' z ⊓
    sqF u' v' x y ⊓ sqF u' v' x z).imp (eqF (tv y) (tv z))).all.all.all

def injectionF {n} (u v : Fin n) : F n :=
  let u' := u.castSucc.castSucc.castSucc
  let v' := v.castSucc.castSucc.castSucc
  let x := (Fin.last n).castSucc.castSucc
  let y := (Fin.last (n+1)).castSucc
  let z := Fin.last (n+2)
  ((squareF u' v' x ⊓ squareF u' v' y ⊓ squareF u' v' z ⊓
    sqF u' v' x z ⊓ sqF u' v' y z).imp (eqF (tv x) (tv y))).all.all.all

def nonontoF {n} (u v : Fin n) : F n :=
  (squareF u.castSucc v.castSucc (Fin.last n) ⊓
    ((squareF u.castSucc.castSucc v.castSucc.castSucc (Fin.last (n+1))).imp
      (sqF u.castSucc.castSucc v.castSucc.castSucc
        (Fin.last (n+1)) (Fin.last n).castSucc).not).all).ex

def witnessF {n} (u v : Fin n) : F n :=
  (eqF (commT u v) oneT).not ⊓ totalF u v ⊓ functionalF u v ⊓
      injectionF u v ⊓ nonontoF u v

@[simp] theorem witnessF_realize {G : Type*} [Group G] {n} (p : Empty → G)
    (xs : Fin n → G) (u v : Fin n) :
    (witnessF u v).Realize p xs ↔ InfiniteWitness (xs u) (xs v) := by
  simp [witnessF,totalF,functionalF,injectionF,nonontoF,InfiniteWitness,and_imp,and_assoc]

def witnessSentence : groupLanguage.Sentence :=
  (witnessF (Fin.last 0).castSucc (Fin.last 1)).ex.ex

theorem witnessSentence_realize (G : Type*) [Group G] :
    G ⊨ witnessSentence ↔ ∃ u v : G, InfiniteWitness u v := by
  simp only [Sentence.Realize,Formula.Realize,witnessSentence,
    BoundedFormula.realize_ex,witnessF_realize,Fin.snoc_castSucc,Fin.snoc_last]

theorem rational_realizes : Heisenberg ℚ ⊨ witnessSentence :=
  (witnessSentence_realize _).mpr ⟨_,_,Heisenberg.rational_witness⟩

theorem finite_not_realizes (G : Type*) [Group G] [Finite G] :
    ¬G ⊨ witnessSentence := by
  intro h
  obtain ⟨u,v,huv⟩ := (witnessSentence_realize G).mp h
  exact finite_no_witness u v huv

theorem not_ultraproduct_finite {ι : Type*} (M : ι → Type*)
    [∀ i, Group (M i)] [∀ i, Finite (M i)] (U : Ultrafilter ι) :
    ¬ (Heisenberg ℚ ≅[groupLanguage] ((U : Filter ι).Product M)) := by
  intro he
  have hu : ((U : Filter ι).Product M) ⊨ witnessSentence :=
    ((elementarilyEquivalent_iff.mp he) witnessSentence).mp rational_realizes
  have h := (Ultraproduct.sentence_realize (M:=M) (u:=U) witnessSentence).mp hu
  have hf : ∀ᶠ i : ι in (U : Filter ι), False := h.mono (fun i hi=>finite_not_realizes (M i) hi)
  exact (Ultrafilter.neBot U).ne (Filter.eventually_false_iff_eq_bot.mp hf)

#print axioms witnessSentence_realize
#print axioms rational_realizes
#print axioms finite_not_realizes
#print axioms not_ultraproduct_finite
end P022

