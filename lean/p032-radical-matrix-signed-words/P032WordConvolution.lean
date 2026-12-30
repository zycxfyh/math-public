/- Candidate antipode/convolution on the actual signed unshuffle word model.
No general Hopf algebra or super Lie library is assumed. -/
import P032SignedUnshuffle
import P032WeightedDynkin
namespace P032.Shuffle
variable {α : Type*}

theorem oddSign_add (m n : ℕ) :
    oddSign (m+n)=oddSign m*oddSign n := by
  by_cases hm : m%2=0 <;> by_cases hn : n%2=0
  · have h : (m+n)%2=0 := by omega
    simp [oddSign,hm,hn,h]
  · have h : (m+n)%2≠0 := by omega
    simp [oddSign,hm,hn,h]
  · have h : (m+n)%2≠0 := by omega
    simp [oddSign,hm,hn,h]
  · have h : (m+n)%2=0 := by omega
    simp [oddSign,hm,hn,h]

def antiSign : List α → ℤ
  | []=>1
  | _::w=>-oddSign w.length*antiSign w

theorem biEval_congr_support (ts : List (BiTerm α))
    (f g : List α→List α→ℤ)
    (h : ∀ t∈ts,f t.2.1 t.2.2=g t.2.1 t.2.2) :
    biEval ts f=biEval ts g := by
  induction ts with
  | nil=>rfl
  | cons t ts ih=>
    change t.1*f t.2.1 t.2.2+biEval ts f=
      t.1*g t.2.1 t.2.2+biEval ts g
    rw [h t (by simp),ih (fun z hz=>h z (by simp [hz]))]

theorem biEval_scale (ts : List (BiTerm α)) (s : ℤ)
    (f : List α→List α→ℤ) :
    biEval ts (fun u v=>s*f u v)=s*biEval ts f := by
  induction ts with
  | nil=>simp [biEval]
  | cons t ts ih=>
    change t.1*(s*f t.2.1 t.2.2)+biEval ts (fun u v=>s*f u v)=
      s*(t.1*f t.2.1 t.2.2+biEval ts f)
    rw [ih]
    ring

theorem biEval_add (ts : List (BiTerm α)) (f g : List α→List α→ℤ) :
    biEval ts (fun u v=>f u v+g u v)=biEval ts f+biEval ts g := by
  induction ts with
  | nil=>rfl
  | cons t ts ih=>
    change t.1*(f t.2.1 t.2.2+g t.2.1 t.2.2)+
      biEval ts (fun u v=>f u v+g u v)=
      (t.1*f t.2.1 t.2.2+biEval ts f)+(t.1*g t.2.1 t.2.2+biEval ts g)
    rw [ih]
    ring

/-- Evaluate the signed reversal antipode convolution with the identity. -/
def antiConv (w : List α) (f : List α→ℤ) : ℤ :=
  biEval (unshuffle w) (fun u v=>antiSign v*f (u++v.reverse))

/-- Same convolution with arbitrary integral weight depending on the left word. -/
def weightedConv (E : List α→ℤ) (w : List α) (f : List α→ℤ) : ℤ :=
  biEval (unshuffle w) (fun u v=>E u*(antiSign v*f (u++v.reverse)))

theorem right_convolution (E : List α→ℤ) (a : α) (w : List α)
    (f : List α→ℤ) :
    biEval (unshuffle w)
      (fun u v=>oddSign u.length*(E u*(antiSign (a::v)*f (u++(a::v).reverse)))) =
      -oddSign w.length*weightedConv E w (fun z=>f (z++[a])) := by
  rw [weightedConv,←biEval_scale]
  apply biEval_congr_support
  intro t ht
  have h:=unshuffle_support_length w t ht
  have hs : oddSign t.2.1.length*oddSign t.2.2.length=oddSign w.length := by
    rw [←oddSign_add,h]
  simp only [antiSign,List.reverse_cons,List.append_assoc]
  calc
    _ = -(oddSign t.2.1.length*oddSign t.2.2.length)*
        (E t.2.1*(antiSign t.2.2*f (t.2.1++(t.2.2.reverse++[a])))) := by ring
    _ = _ := by rw [hs]

theorem antiConv_cons (a : α) (w : List α) (f : List α→ℤ) :
    antiConv (a::w) f=antiConv w (fun z=>f (a::z))-
      oddSign w.length*antiConv w (fun z=>f (z++[a])) := by
  rw [antiConv,unshuffle_eval_cons]
  have hr:=right_convolution (fun _ : List α=>1) a w f
  simp only [one_mul,weightedConv] at hr
  rw [hr]
  change antiConv w (fun z=>f (a::z)) +
    (-oddSign w.length)*antiConv w (fun z=>f (z++[a]))=_
  ring

/-- Antipode cancellation on every positive word, with exact arbitrary
coefficient tests; the empty word instead evaluates the unit. -/
theorem antiConv_positive (w : List α) (hw : w≠[]) (f : List α→ℤ) :
    antiConv w f=0 := by
  induction w generalizing f with
  | nil=>exact (hw rfl).elim
  | cons a w ih=>
    rw [antiConv_cons]
    by_cases h : w=[]
    · subst w
      simp [antiConv,unshuffle,antiSign,biEval,oddSign]
    · rw [ih h,ih h,mul_zero,sub_zero]

def letterWeight (L : α→Bool) (a : α) : ℤ := if L a then 1 else 0
def countWeight (L : α→Bool) : List α→ℤ
  | []=>0
  | a::w=>letterWeight L a+countWeight L w

theorem weightedConv_cons (L : α→Bool) (a : α) (w : List α)
    (f : List α→ℤ) :
    weightedConv (countWeight L) (a::w) f =
      letterWeight L a*antiConv w (fun z=>f (a::z))+
      weightedConv (countWeight L) w (fun z=>f (a::z))-
      oddSign w.length*weightedConv (countWeight L) w (fun z=>f (z++[a])) := by
  rw [weightedConv,unshuffle_eval_cons,right_convolution]
  change biEval (unshuffle w)
    (fun u v=>(letterWeight L a+countWeight L u)*
      (antiSign v*f ((a::u)++v.reverse)))+
    (-oddSign w.length)*weightedConv (countWeight L) w (fun z=>f (z++[a]))=_
  have h :
      biEval (unshuffle w) (fun u v=>(letterWeight L a+countWeight L u)*
          (antiSign v*f ((a::u)++v.reverse))) =
      letterWeight L a*antiConv w (fun z=>f (a::z))+
      weightedConv (countWeight L) w (fun z=>f (a::z)) := by
    simp only [add_mul]
    rw [biEval_add,biEval_scale]
    rfl
  rw [h]
  ring

/-- Exact all-word weighted convolution equals the accepted right-nested
superbracket at each integral coefficient test. This is E*S, not a
stand-in for PBW or a proof of all primitive retractions. -/
theorem weightedConv_dynkin (L : α→Bool) (w : List α) (f : List α→ℤ) :
    weightedConv (countWeight L) w f=eval (dynkin L w) f := by
  induction w generalizing f with
  | nil=>simp [weightedConv,countWeight,unshuffle,antiSign,biEval,dynkin,eval]
  | cons a w ih=>
    by_cases h : w=[]
    · subst w
      rw [weightedConv_cons]
      by_cases ha : L a <;>
        simp [weightedConv,countWeight,letterWeight,antiConv,unshuffle,
          antiSign,biEval,oddSign,dynkin,ha,eval]
    · rw [weightedConv_cons,antiConv_positive w h,ih,ih,
        dynkin_prefix L a w h,eval_bracketPrefix]
      ring

#print axioms antiConv_positive
#print axioms weightedConv_dynkin
end P032.Shuffle
