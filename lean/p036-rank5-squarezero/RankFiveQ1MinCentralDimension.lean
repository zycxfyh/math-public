import RankFiveQ1MinCentralForms
noncomputable section
namespace RankFiveQ1MinCentral
open RankFiveQ1DoubleWord RankFiveQ1RepeatedFullFacts RankFiveQ1RepeatedScale RankFiveQ1MinProbe RankFiveQ1MinWordClosure
variable {K W:Type*} [Field K] [AddCommGroup W] [Module K W]
local notation "E" => Module.End K W
theorem dim_positive [FiniteDimensional K W] (A N:E)(rel:Relations A N 0 0)(long:∀l:List Bool,5≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows A N 0 0 v w i=0)(hTwo:(2:K)≠0)(hz:(word A N [true,true]) w≠0)
    (branch:let S:=Submodule.span K {(word A N [false,true,true]) w}; S.mkQ ((word A N [false,true,false]) w)≠0):
    6≤Module.finrank K W:=by
  let z:W:=(word A N [true,true]) w
  let h:W:=(word A N [false,true,true]) w
  let S:=Submodule.span K {h}
  let π:=S.mkQ
  have hNz:N z=h:=rfl
  have hNh:N h=0:=form_NNAAw A N rel long v w hy hTwo
  have hπz:π z≠0:=quotient_nonzero N z h hz hNz hNh
  have hπh:π h=0:=by
    change h∈LinearMap.ker S.mkQ
    rw [Submodule.ker_mkQ]
    exact Submodule.mem_span_singleton_self h
  change π ((word A N [false,true,false]) w)≠0 at branch
  let V:Fin 6→W:=![(word A N []) v,(word A N []) w,(word A N [false]) v,(word A N [true]) v,(word A N [true,false]) v,(word A N [true,true]) w]
  let L:Fin 6→W→ₗ[K](W ⧸ S):=![π.comp (word A N [true,true,false]),π.comp (word A N [false,true,false]),π.comp (word A N [true,true]),π.comp (word A N [true,false]),π.comp (word A N [true]),π.comp (word A N [])]
  apply RankFiveQ1MinProbe.dimension V L
  · intro i; fin_cases i
    · change π ((word A N [true,true,false]) v)≠0
      rw [form_AANv A N rel long v w hy hTwo]
      simp [map_add,map_smul,hπz,branch,z]
    · change π ((word A N [false,true,false]) w)≠0
      exact branch
    · change π ((word A N [true,true,false]) v)≠0
      rw [form_AANv A N rel long v w hy hTwo]
      simp [map_add,map_smul,hπz,branch,z]
    · change π ((word A N [true,false,true]) v)≠0
      rw [form_ANAv A N rel long v w hy hTwo]
      simp [map_add,map_smul,hπz,branch,z]
    · change π ((word A N [true,true,false]) v)≠0
      rw [form_AANv A N rel long v w hy hTwo]
      simp [map_add,map_smul,hπz,branch,z]
    · change π ((word A N [true,true]) w)≠0
      exact hπz
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij
    · change π ((word A N [true,true,false]) w)=0
      rw [form_AANw A N rel long v w hy hTwo]
      simp [map_add,map_smul,hπh,h]
    · change π ((word A N [true,true,false,false]) v)=0
      rw [form_AANNv A N rel long v w hy hTwo]
      simp [map_add,map_smul,hπh,h]
    · change π ((word A N [true,true,false,true]) v)=0
      rw [form_AANAv A N rel long v w hy hTwo]
      simp [map_add,map_smul,hπh,h]
    · change π ((word A N [true,true,false,true,false]) v)=0
      simp [long [true,true,false,true,false] (by decide)]
    · change π ((word A N [true,true,false,true,true]) w)=0
      simp [long [true,true,false,true,true] (by decide)]
    · change π ((word A N [false,true,false,false]) v)=0
      rw [form_NANNv A N rel long v w hy hTwo]
      simp [map_add,map_smul,hπh,h]
    · change π ((word A N [false,true,false,true]) v)=0
      rw [form_NANAv A N rel long v w hy hTwo]
      simp [map_add,map_smul,hπh,h]
    · change π ((word A N [false,true,false,true,false]) v)=0
      simp [long [false,true,false,true,false] (by decide)]
    · change π ((word A N [false,true,false,true,true]) w)=0
      simp [long [false,true,false,true,true] (by decide)]
    · change π ((word A N [true,true,true]) v)=0
      rw [form_AAAv A N rel long v w hy hTwo]
      simp [map_add,map_smul,hπh,h]
    · change π ((word A N [true,true,true,false]) v)=0
      rw [form_AAANv A N rel long v w hy hTwo]
      simp [map_add,map_smul,hπh,h]
    · change π ((word A N [true,true,true,true]) w)=0
      rw [form_AAAAw A N rel long v w hy hTwo]
      simp [map_add,map_smul,hπh,h]
    · change π ((word A N [true,false,true,false]) v)=0
      rw [form_ANANv A N rel long v w hy hTwo]
      simp [map_add,map_smul,hπh,h]
    · change π ((word A N [true,false,true,true]) w)=0
      rw [form_ANAAw A N rel long v w hy hTwo]
      simp [map_add,map_smul,hπh,h]
    · change π ((word A N [true,true,true]) w)=0
      rw [form_AAAw A N rel long v w hy hTwo]
      simp [map_add,map_smul,hπh,h]
#print axioms dim_positive

theorem dim_zero [FiniteDimensional K W] (A N:E)(rel:Relations A N 0 0)(long:∀l:List Bool,5≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows A N 0 0 v w i=0)(hTwo:(2:K)≠0)(hz:(word A N [true,true]) w≠0)
    (branch:let S:=Submodule.span K {(word A N [false,true,true]) w}; S.mkQ ((word A N [false,true,false]) w)=0):
    6≤Module.finrank K W:=by
  let z:W:=(word A N [true,true]) w
  let h:W:=(word A N [false,true,true]) w
  let S:=Submodule.span K {h}
  let π:=S.mkQ
  have hNz:N z=h:=rfl
  have hNh:N h=0:=form_NNAAw A N rel long v w hy hTwo
  have hπz:π z≠0:=quotient_nonzero N z h hz hNz hNh
  have hπh:π h=0:=by
    change h∈LinearMap.ker S.mkQ
    rw [Submodule.ker_mkQ]
    exact Submodule.mem_span_singleton_self h
  change π ((word A N [false,true,false]) w)=0 at branch
  let V:Fin 6→W:=![(word A N []) v,(word A N []) w,(word A N [false]) v,(word A N [false]) w,(word A N [true,false]) v,(word A N [true,true]) w]
  let L:Fin 6→W→ₗ[K](W ⧸ S):=![π.comp (word A N [true,true,false]),π.comp (word A N [true,false,false]),π.comp (word A N [true,true]),π.comp (word A N [true,false]),π.comp (word A N [true]),π.comp (word A N [])]
  apply RankFiveQ1MinProbe.dimension V L
  · intro i; fin_cases i
    · change π ((word A N [true,true,false]) v)≠0
      rw [form_AANv A N rel long v w hy hTwo]
      simp [map_add,map_smul,hπz,branch,z]
    · change π ((word A N [true,false,false]) w)≠0
      rw [form_ANNw A N rel long v w hy hTwo]
      simp [map_add,map_smul,hπz,branch,z]
    · change π ((word A N [true,true,false]) v)≠0
      rw [form_AANv A N rel long v w hy hTwo]
      simp [map_add,map_smul,hπz,branch,z]
    · change π ((word A N [true,false,false]) w)≠0
      rw [form_ANNw A N rel long v w hy hTwo]
      simp [map_add,map_smul,hπz,branch,z]
    · change π ((word A N [true,true,false]) v)≠0
      rw [form_AANv A N rel long v w hy hTwo]
      simp [map_add,map_smul,hπz,branch,z]
    · change π ((word A N [true,true]) w)≠0
      exact hπz
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij
    · change π ((word A N [true,true,false]) w)=0
      rw [form_AANw A N rel long v w hy hTwo]
      simp [map_add,map_smul,hπh,h]
    · change π ((word A N [true,true,false,false]) v)=0
      rw [form_AANNv A N rel long v w hy hTwo]
      simp [map_add,map_smul,hπh,h]
    · change π ((word A N [true,true,false,false]) w)=0
      rw [form_AANNw A N rel long v w hy hTwo]
      simp [map_add,map_smul,hπh,h]
    · change π ((word A N [true,true,false,true,false]) v)=0
      simp [long [true,true,false,true,false] (by decide)]
    · change π ((word A N [true,true,false,true,true]) w)=0
      simp [long [true,true,false,true,true] (by decide)]
    · change π ((word A N [true,false,false,false]) v)=0
      rw [form_ANNNv A N rel long v w hy hTwo]
      simp [map_add,map_smul,hπh,h]
    · change π ((word A N [true,false,false,false]) w)=0
      rw [form_ANNNw A N rel long v w hy hTwo]
      simp [map_add,map_smul,hπh,h]
    · change π ((word A N [true,false,false,true,false]) v)=0
      simp [long [true,false,false,true,false] (by decide)]
    · change π ((word A N [true,false,false,true,true]) w)=0
      simp [long [true,false,false,true,true] (by decide)]
    · change π ((word A N [true,true,false]) w)=0
      rw [form_AANw A N rel long v w hy hTwo]
      simp [map_add,map_smul,hπh,h]
    · change π ((word A N [true,true,true,false]) v)=0
      rw [form_AAANv A N rel long v w hy hTwo]
      simp [map_add,map_smul,hπh,h]
    · change π ((word A N [true,true,true,true]) w)=0
      rw [form_AAAAw A N rel long v w hy hTwo]
      simp [map_add,map_smul,hπh,h]
    · change π ((word A N [true,false,true,false]) v)=0
      rw [form_ANANv A N rel long v w hy hTwo]
      simp [map_add,map_smul,hπh,h]
    · change π ((word A N [true,false,true,true]) w)=0
      rw [form_ANAAw A N rel long v w hy hTwo]
      simp [map_add,map_smul,hπh,h]
    · change π ((word A N [true,true,true]) w)=0
      rw [form_AAAw A N rel long v w hy hTwo]
      simp [map_add,map_smul,hπh,h]
#print axioms dim_zero

theorem square_seed_zero [FiniteDimensional K W] (A N:E)(rel:Relations A N 0 0)(long:∀l:List Bool,5≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows A N 0 0 v w i=0)(hTwo:(2:K)≠0)(hd:Module.finrank K W≤5):
    (word A N [true,true]) w=0:=by
  by_contra hz
  by_cases h:(Submodule.span K {(word A N [false,true,true]) w}).mkQ ((word A N [false,true,false]) w)=0
  · have hh:=dim_zero A N rel long v w hy hTwo hz h
    omega
  · have hh:=dim_positive A N rel long v w hy hTwo hz h
    omega
#print axioms square_seed_zero

end RankFiveQ1MinCentral
