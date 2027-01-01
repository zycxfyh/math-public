import P022FGGroup
import P022SquareSentence

namespace P022
open FirstOrder FirstOrder.Language
open scoped FirstOrder Filter

def commExpr {n : ℕ} (x y : T n) : T n :=
  mulT (mulT (mulT x y) (invT x)) (invT y)

@[simp] theorem commExpr_realize {G : Type*} [Group G] {n : ℕ}
    (v : Empty → G) (xs : Fin n → G) (x y : T n) :
    (commExpr x y).realize (Sum.elim v xs) =
      gcom (x.realize (Sum.elim v xs)) (y.realize (Sum.elim v xs)) := by
  simp [commExpr,gcom]

def squareRootSentence : groupLanguage.Sentence :=
  (eqF (mulT (tv (Fin.last 1)) (tv (Fin.last 1)))
    (tv (Fin.last 0).castSucc)).ex.all

def classTwoSentence : groupLanguage.Sentence :=
  (eqF (commExpr (commT (Fin.last 0).castSucc.castSucc
    (Fin.last 1).castSucc) (tv (Fin.last 2))) oneT).all.all.all

theorem squareRootSentence_realize (G : Type*) [Group G] :
    G ⊨ squareRootSentence ↔ SquareSurjective G := by
  simp only [Sentence.Realize,Formula.Realize,squareRootSentence,SquareSurjective,
    BoundedFormula.realize_all,BoundedFormula.realize_ex,eqF_realize,mulT_realize,tv_realize,
    Fin.snoc_castSucc,Fin.snoc_last]

theorem classTwoSentence_realize (G : Type*) [Group G] :
    G ⊨ classTwoSentence ↔ LiteralClassTwo G := by
  simp only [Sentence.Realize,Formula.Realize,classTwoSentence,LiteralClassTwo,
    BoundedFormula.realize_all,eqF_realize,commExpr_realize,commT_realize,tv_realize,oneT_realize,
    Fin.snoc_castSucc,Fin.snoc_last]

theorem rational_square_surjective : SquareSurjective (Heisenberg ℚ) := by
  intro x
  refine ⟨⟨x.a/2,x.b/2,x.c/2-x.a*x.b/8⟩,?_⟩
  ext <;> simp <;> ring

theorem rational_literal_class_two : LiteralClassTwo (Heisenberg ℚ) :=
  fun x y z => Heisenberg.class_two x y z

theorem rational_squareRootSentence : Heisenberg ℚ ⊨ squareRootSentence :=
  (squareRootSentence_realize _).mpr rational_square_surjective

theorem rational_classTwoSentence : Heisenberg ℚ ⊨ classTwoSentence :=
  (classTwoSentence_realize _).mpr rational_literal_class_two

end P022
