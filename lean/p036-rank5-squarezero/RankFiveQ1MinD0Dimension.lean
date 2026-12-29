import RankFiveQ1MinD0Forms
noncomputable section
namespace RankFiveQ1MinD0
open RankFiveQ1DoubleWord RankFiveQ1RepeatedFullFacts RankFiveQ1RepeatedScale RankFiveQ1MinProbe RankFiveQ1MinWordClosure
variable {K W:Type*} [Field K] [AddCommGroup W] [Module K W]
local notation "E" => Module.End K W
theorem dim_d0 [FiniteDimensional K W] (A N:E)(rel:Relations A N 1 0)(long:∀l:List Bool,5≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows2 A N 0 (-1) v w i=0)(hTwo:(2:K)≠0)(hz:(word A N [true,true]) w≠0):
    7≤Module.finrank K W:=by
  let V:Fin 7→W:=![(word A N []) v,(word A N []) w,(word A N [true]) v,(word A N [false]) v,(word A N [true]) w,(word A N [true,true]) v,(word A N [true,true]) w]
  let L:Fin 7→W→ₗ[K]W:=![(4:K) • (word A N [true,true,true]),(2:K) • (word A N [true,false,false]),(4:K) • (word A N [true,false]),(4:K) • (word A N [true,true]),(2:K) • (word A N [false,false]),(4:K) • (word A N [true]),word A N []]
  apply RankFiveQ1MinProbe.dimension V L
  · intro i; fin_cases i
    · change (4:K) • ((word A N [true,true,true]) v)≠0
      rw [form_AAAv A N rel long v w hy hTwo]
      simp [hz]
    · change (2:K) • ((word A N [true,false,false]) w)≠0
      rw [form_ANNw A N rel long v w hy hTwo]
      simp [hz]
    · change (4:K) • ((word A N [true,false,true]) v)≠0
      rw [form_ANAv A N rel long v w hy hTwo]
      simp [hz]
    · change (4:K) • ((word A N [true,true,false]) v)≠0
      rw [form_AANv A N rel long v w hy hTwo]
      simp [hz]
    · change (2:K) • ((word A N [false,false,true]) w)≠0
      rw [form_NNAw A N rel long v w hy hTwo]
      simp [hz]
    · change (4:K) • ((word A N [true,true,true]) v)≠0
      rw [form_AAAv A N rel long v w hy hTwo]
      simp [hz]
    · change (word A N [true,true]) w≠0
      exact hz
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij
    · change (4:K) • ((word A N [true,true,true]) w)=0
      rw [form_AAAw A N rel long v w hy hTwo]
      simp
    · change (4:K) • ((word A N [true,true,true,true]) v)=0
      rw [form_AAAAv A N rel long v w hy hTwo]
      simp
    · change (4:K) • ((word A N [true,true,true,false]) v)=0
      rw [form_AAANv A N rel long v w hy hTwo]
      simp
    · change (4:K) • ((word A N [true,true,true,true]) w)=0
      rw [form_AAAAw A N rel long v w hy hTwo]
      simp
    · change (4:K) • ((word A N [true,true,true,true,true]) v)=0
      simp [long [true,true,true,true,true] (by decide)]
    · change (4:K) • ((word A N [true,true,true,true,true]) w)=0
      simp [long [true,true,true,true,true] (by decide)]
    · change (2:K) • ((word A N [true,false,false,true]) v)=0
      rw [form_ANNAv A N rel long v w hy hTwo]
      simp
    · change (2:K) • ((word A N [true,false,false,false]) v)=0
      rw [form_ANNNv A N rel long v w hy hTwo]
      simp
    · change (2:K) • ((word A N [true,false,false,true]) w)=0
      rw [form_ANNAw A N rel long v w hy hTwo]
      simp
    · change (2:K) • ((word A N [true,false,false,true,true]) v)=0
      simp [long [true,false,false,true,true] (by decide)]
    · change (2:K) • ((word A N [true,false,false,true,true]) w)=0
      simp [long [true,false,false,true,true] (by decide)]
    · change (4:K) • ((word A N [true,false,false]) v)=0
      rw [form_ANNv A N rel long v w hy hTwo]
      simp
    · change (4:K) • ((word A N [true,false,true]) w)=0
      rw [form_ANAw A N rel long v w hy hTwo]
      simp
    · change (4:K) • ((word A N [true,false,true,true]) v)=0
      rw [form_ANAAv A N rel long v w hy hTwo]
      simp
    · change (4:K) • ((word A N [true,false,true,true]) w)=0
      rw [form_ANAAw A N rel long v w hy hTwo]
      simp
    · change (4:K) • ((word A N [true,true,true]) w)=0
      rw [form_AAAw A N rel long v w hy hTwo]
      simp
    · change (4:K) • ((word A N [true,true,true,true]) v)=0
      rw [form_AAAAv A N rel long v w hy hTwo]
      simp
    · change (4:K) • ((word A N [true,true,true,true]) w)=0
      rw [form_AAAAw A N rel long v w hy hTwo]
      simp
    · change (2:K) • ((word A N [false,false,true,true]) v)=0
      rw [form_NNAAv A N rel long v w hy hTwo]
      simp
    · change (2:K) • ((word A N [false,false,true,true]) w)=0
      rw [form_NNAAw A N rel long v w hy hTwo]
      simp
    · change (4:K) • ((word A N [true,true,true]) w)=0
      rw [form_AAAw A N rel long v w hy hTwo]
      simp
#print axioms dim_d0

theorem square_seed_zero [FiniteDimensional K W] (A N:E)(rel:Relations A N 1 0)(long:∀l:List Bool,5≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows2 A N 0 (-1) v w i=0)(hTwo:(2:K)≠0)(hd:Module.finrank K W≤5):
    (word A N [true,true]) w=0:=by
  by_contra hz
  have hh:=dim_d0 A N rel long v w hy hTwo hz
  omega
#print axioms square_seed_zero

end RankFiveQ1MinD0
