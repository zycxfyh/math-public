import RankFiveQ1MinD0Dimension
noncomputable section
namespace RankFiveQ1MinD0
open RankFiveQ1DoubleWord RankFiveQ1RepeatedFullFacts RankFiveQ1RepeatedScale RankFiveQ1MinProbe RankFiveQ1MinWordClosure
variable {K W:Type*} [Field K] [AddCommGroup W] [Module K W]
local notation "E" => Module.End K W
theorem kill_v (A N:E)(rel:Relations A N 1 0)(long:∀l:List Bool,5≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows2 A N 0 (-1) v w i=0)(hTwo:(2:K)≠0)(hz:(word A N [true,true]) w=0)(l:List Bool)(hc:3≤l.count true):word A N l v=0:=by
  match l with
  | [] => simp at hc
  | [true] => simp at hc
  | [false] => simp at hc
  | [true,true] => simp at hc
  | [true,false] => simp at hc
  | [false,true] => simp at hc
  | [false,false] => simp at hc
  | [true,true,true] =>
    have h:=form_AAAv A N rel long v w hy hTwo
    have hh:word A N [false,true,true] w=0:=by change N (word A N [true,true] w)=0;rw [hz,map_zero]
    simp [hz,hh] at h
    have h4:(4:K)≠0:=by convert mul_ne_zero hTwo hTwo using 1 <;> ring
    exact h.resolve_left h4
  | [true,true,false] => simp at hc
  | [true,false,true] => simp at hc
  | [true,false,false] => simp at hc
  | [false,true,true] => simp at hc
  | [false,true,false] => simp at hc
  | [false,false,true] => simp at hc
  | [false,false,false] => simp at hc
  | [true,true,true,true] =>
    have h:=form_AAAAv A N rel long v w hy hTwo
    exact h
  | [true,true,true,false] =>
    have h:=form_AAANv A N rel long v w hy hTwo
    exact h
  | [true,true,false,true] =>
    have h:=form_AANAv A N rel long v w hy hTwo
    exact h
  | [true,true,false,false] => simp at hc
  | [true,false,true,true] =>
    have h:=form_ANAAv A N rel long v w hy hTwo
    exact h
  | [true,false,true,false] => simp at hc
  | [true,false,false,true] => simp at hc
  | [true,false,false,false] => simp at hc
  | [false,true,true,true] =>
    have h:=form_NAAAv A N rel long v w hy hTwo
    exact h
  | [false,true,true,false] => simp at hc
  | [false,true,false,true] => simp at hc
  | [false,true,false,false] => simp at hc
  | [false,false,true,true] => simp at hc
  | [false,false,true,false] => simp at hc
  | [false,false,false,true] => simp at hc
  | [false,false,false,false] => simp at hc
  | a::b::c::d::e::t => rw [long _ (by simp),LinearMap.zero_apply]
#print axioms kill_v
theorem kill_w (A N:E)(rel:Relations A N 1 0)(long:∀l:List Bool,5≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows2 A N 0 (-1) v w i=0)(hTwo:(2:K)≠0)(hz:(word A N [true,true]) w=0)(l:List Bool)(hc:2≤l.count true):word A N l w=0:=by
  match l with
  | [] => simp at hc
  | [true] => simp at hc
  | [false] => simp at hc
  | [true,true] => exact hz
  | [true,false] => simp at hc
  | [false,true] => simp at hc
  | [false,false] => simp at hc
  | [true,true,true] =>
    have h:=form_AAAw A N rel long v w hy hTwo
    exact h
  | [true,true,false] =>
    have h:=form_AANw A N rel long v w hy hTwo
    exact h
  | [true,false,true] =>
    have h:=form_ANAw A N rel long v w hy hTwo
    exact h
  | [true,false,false] => simp at hc
  | [false,true,true] =>
    have h:=form_NAAw A N rel long v w hy hTwo
    exact h
  | [false,true,false] => simp at hc
  | [false,false,true] => simp at hc
  | [false,false,false] => simp at hc
  | [true,true,true,true] =>
    have h:=form_AAAAw A N rel long v w hy hTwo
    exact h
  | [true,true,true,false] =>
    have h:=form_AAANw A N rel long v w hy hTwo
    exact h
  | [true,true,false,true] =>
    have h:=form_AANAw A N rel long v w hy hTwo
    exact h
  | [true,true,false,false] =>
    have h:=form_AANNw A N rel long v w hy hTwo
    exact h
  | [true,false,true,true] =>
    have h:=form_ANAAw A N rel long v w hy hTwo
    exact h
  | [true,false,true,false] =>
    have h:=form_ANANw A N rel long v w hy hTwo
    exact h
  | [true,false,false,true] =>
    have h:=form_ANNAw A N rel long v w hy hTwo
    exact h
  | [true,false,false,false] => simp at hc
  | [false,true,true,true] =>
    have h:=form_NAAAw A N rel long v w hy hTwo
    exact h
  | [false,true,true,false] =>
    have h:=form_NAANw A N rel long v w hy hTwo
    exact h
  | [false,true,false,true] =>
    have h:=form_NANAw A N rel long v w hy hTwo
    exact h
  | [false,true,false,false] => simp at hc
  | [false,false,true,true] =>
    have h:=form_NNAAw A N rel long v w hy hTwo
    exact h
  | [false,false,true,false] => simp at hc
  | [false,false,false,true] => simp at hc
  | [false,false,false,false] => simp at hc
  | a::b::c::d::e::t => rw [long _ (by simp),LinearMap.zero_apply]
#print axioms kill_w
theorem min_degree_words [FiniteDimensional K W] (A N:E)(rel:Relations A N 1 0)(long:∀l:List Bool,5≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows2 A N 0 (-1) v w i=0)(hTwo:(2:K)≠0)
    (hd:Module.finrank K W≤5)(gen:Gen A N v w):
    (∀l:List Bool,3≤l.count true→word A N l=0)∧
    (∀l:List Bool,2≤l.count true→word A N l w=0):=by
  have hz:=square_seed_zero A N rel long v w hy hTwo hd
  exact ⟨op_of_generators A N v w gen 3 (kill_v A N rel long v w hy hTwo hz) (fun l h=>kill_w A N rel long v w hy hTwo hz l (by omega)),
    kill_w A N rel long v w hy hTwo hz⟩
#print axioms min_degree_words
end RankFiveQ1MinD0
