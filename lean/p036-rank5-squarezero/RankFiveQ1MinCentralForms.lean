import RankFiveQ1MinCentralIdentities1
import RankFiveQ1MinCentralIdentities2
import RankFiveQ1MinCentralIdentities3
import RankFiveQ1MinCentralIdentities4
import RankFiveQ1MinCentralIdentities5
import RankFiveQ1MinCentralIdentities6
import RankFiveQ1MinProbe
import RankFiveQ1MinWordClosure

noncomputable section
namespace RankFiveQ1MinCentral
open RankFiveQ1DoubleWord RankFiveQ1RepeatedFullFacts RankFiveQ1RepeatedScale RankFiveQ1MinProbe RankFiveQ1MinWordClosure
variable {K W:Type*} [Field K] [AddCommGroup W] [Module K W]
local notation "E" => Module.End K W
theorem form_AAAAv (A N:E)(rel:Relations A N 0 0)(long:∀l:List Bool,5≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows A N 0 0 v w i=0)(hTwo:(2:K)≠0): (word A N [true,true,true,true]) v=(0:W):=by
  have h:=norm_AAAAv A N rel long v w hy hTwo
  linear_combination (norm:=module) h

theorem form_AAAAw (A N:E)(rel:Relations A N 0 0)(long:∀l:List Bool,5≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows A N 0 0 v w i=0)(hTwo:(2:K)≠0): (word A N [true,true,true,true]) w=(0:W):=by
  have h:=norm_AAAAw A N rel long v w hy hTwo
  linear_combination (norm:=module) h

theorem form_AAANv (A N:E)(rel:Relations A N 0 0)(long:∀l:List Bool,5≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows A N 0 0 v w i=0)(hTwo:(2:K)≠0): (word A N [true,true,true,false]) v=(0:W):=by
  have h:=norm_AAANv A N rel long v w hy hTwo
  have hh:(4:K) • ((word A N [true,true,true,false]) v)=0:=by linear_combination (norm:=module) h
  have hk:(4:K)≠0:=by convert mul_ne_zero hTwo hTwo using 1 <;> ring
  exact (smul_eq_zero.mp hh).resolve_left hk

theorem form_AAANw (A N:E)(rel:Relations A N 0 0)(long:∀l:List Bool,5≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows A N 0 0 v w i=0)(hTwo:(2:K)≠0): (word A N [true,true,true,false]) w=(0:W):=by
  have h:=norm_AAANw A N rel long v w hy hTwo
  have hh:(4:K) • ((word A N [true,true,true,false]) w)=0:=by linear_combination (norm:=module) h
  have hk:(4:K)≠0:=by convert mul_ne_zero hTwo hTwo using 1 <;> ring
  exact (smul_eq_zero.mp hh).resolve_left hk

theorem form_AANAv (A N:E)(rel:Relations A N 0 0)(long:∀l:List Bool,5≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows A N 0 0 v w i=0)(hTwo:(2:K)≠0): (word A N [true,true,false,true]) v=(0:W):=by
  have h:=norm_AANAv A N rel long v w hy hTwo
  have hh:(4:K) • ((word A N [true,true,false,true]) v)=0:=by linear_combination (norm:=module) h
  have hk:(4:K)≠0:=by convert mul_ne_zero hTwo hTwo using 1 <;> ring
  exact (smul_eq_zero.mp hh).resolve_left hk

theorem form_AANAw (A N:E)(rel:Relations A N 0 0)(long:∀l:List Bool,5≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows A N 0 0 v w i=0)(hTwo:(2:K)≠0): (word A N [true,true,false,true]) w=(0:W):=by
  have h:=norm_AANAw A N rel long v w hy hTwo
  have hh:(4:K) • ((word A N [true,true,false,true]) w)=0:=by linear_combination (norm:=module) h
  have hk:(4:K)≠0:=by convert mul_ne_zero hTwo hTwo using 1 <;> ring
  exact (smul_eq_zero.mp hh).resolve_left hk

theorem form_AANNv (A N:E)(rel:Relations A N 0 0)(long:∀l:List Bool,5≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows A N 0 0 v w i=0)(hTwo:(2:K)≠0): (word A N [true,true,false,false]) v=(0:W):=by
  have h:=norm_AANNv A N rel long v w hy hTwo
  linear_combination (norm:=module) h

theorem form_AANNw (A N:E)(rel:Relations A N 0 0)(long:∀l:List Bool,5≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows A N 0 0 v w i=0)(hTwo:(2:K)≠0): (word A N [true,true,false,false]) w=(0:W):=by
  have h:=norm_AANNw A N rel long v w hy hTwo
  have hh:(4:K) • ((word A N [true,true,false,false]) w)=0:=by linear_combination (norm:=module) h
  have hk:(4:K)≠0:=by convert mul_ne_zero hTwo hTwo using 1 <;> ring
  exact (smul_eq_zero.mp hh).resolve_left hk

theorem form_ANAAv (A N:E)(rel:Relations A N 0 0)(long:∀l:List Bool,5≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows A N 0 0 v w i=0)(hTwo:(2:K)≠0): (word A N [true,false,true,true]) v=(0:W):=by
  have h:=norm_ANAAv A N rel long v w hy hTwo
  linear_combination (norm:=module) h

theorem form_ANAAw (A N:E)(rel:Relations A N 0 0)(long:∀l:List Bool,5≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows A N 0 0 v w i=0)(hTwo:(2:K)≠0): (word A N [true,false,true,true]) w=(0:W):=by
  have h:=norm_ANAAw A N rel long v w hy hTwo
  linear_combination (norm:=module) h

theorem form_ANANv (A N:E)(rel:Relations A N 0 0)(long:∀l:List Bool,5≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows A N 0 0 v w i=0)(hTwo:(2:K)≠0): (word A N [true,false,true,false]) v=(word A N [false,true,true]) w:=by
  have h:=norm_ANANv A N rel long v w hy hTwo
  linear_combination (norm:=module) h

theorem form_ANANw (A N:E)(rel:Relations A N 0 0)(long:∀l:List Bool,5≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows A N 0 0 v w i=0)(hTwo:(2:K)≠0): (word A N [true,false,true,false]) w=(0:W):=by
  have h:=norm_ANANw A N rel long v w hy hTwo
  linear_combination (norm:=module) h

theorem form_ANNAv (A N:E)(rel:Relations A N 0 0)(long:∀l:List Bool,5≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows A N 0 0 v w i=0)(hTwo:(2:K)≠0): (word A N [true,false,false,true]) v=(0:W):=by
  have h:=norm_ANNAv A N rel long v w hy hTwo
  linear_combination (norm:=module) h

theorem form_ANNAw (A N:E)(rel:Relations A N 0 0)(long:∀l:List Bool,5≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows A N 0 0 v w i=0)(hTwo:(2:K)≠0): (word A N [true,false,false,true]) w=(0:W):=by
  have h:=norm_ANNAw A N rel long v w hy hTwo
  linear_combination (norm:=module) h

theorem form_ANNNv (A N:E)(rel:Relations A N 0 0)(long:∀l:List Bool,5≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows A N 0 0 v w i=0)(hTwo:(2:K)≠0): (word A N [true,false,false,false]) v=(0:W):=by
  have h:=norm_ANNNv A N rel long v w hy hTwo
  linear_combination (norm:=module) h

theorem form_ANNNw (A N:E)(rel:Relations A N 0 0)(long:∀l:List Bool,5≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows A N 0 0 v w i=0)(hTwo:(2:K)≠0): (word A N [true,false,false,false]) w=(-1:K) • ((word A N [false,true,true]) w):=by
  have h:=norm_ANNNw A N rel long v w hy hTwo
  linear_combination (norm:=module) h

theorem form_NAAAv (A N:E)(rel:Relations A N 0 0)(long:∀l:List Bool,5≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows A N 0 0 v w i=0)(hTwo:(2:K)≠0): (word A N [false,true,true,true]) v=(0:W):=by
  have h:=norm_NAAAv A N rel long v w hy hTwo
  linear_combination (norm:=module) h

theorem form_NAAAw (A N:E)(rel:Relations A N 0 0)(long:∀l:List Bool,5≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows A N 0 0 v w i=0)(hTwo:(2:K)≠0): (word A N [false,true,true,true]) w=(0:W):=by
  have h:=norm_NAAAw A N rel long v w hy hTwo
  linear_combination (norm:=module) h

theorem form_NAANv (A N:E)(rel:Relations A N 0 0)(long:∀l:List Bool,5≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows A N 0 0 v w i=0)(hTwo:(2:K)≠0): (word A N [false,true,true,false]) v=(-1:K) • ((word A N [false,true,true]) w):=by
  have h:=norm_NAANv A N rel long v w hy hTwo
  linear_combination (norm:=module) h

theorem form_NAANw (A N:E)(rel:Relations A N 0 0)(long:∀l:List Bool,5≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows A N 0 0 v w i=0)(hTwo:(2:K)≠0): (word A N [false,true,true,false]) w=(0:W):=by
  have h:=norm_NAANw A N rel long v w hy hTwo
  linear_combination (norm:=module) h

theorem form_NANAv (A N:E)(rel:Relations A N 0 0)(long:∀l:List Bool,5≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows A N 0 0 v w i=0)(hTwo:(2:K)≠0): (word A N [false,true,false,true]) v=(0:W):=by
  have h:=norm_NANAv A N rel long v w hy hTwo
  linear_combination (norm:=module) h

theorem form_NANAw (A N:E)(rel:Relations A N 0 0)(long:∀l:List Bool,5≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows A N 0 0 v w i=0)(hTwo:(2:K)≠0): (word A N [false,true,false,true]) w=(0:W):=by
  have h:=norm_NANAw A N rel long v w hy hTwo
  linear_combination (norm:=module) h

theorem form_NANNv (A N:E)(rel:Relations A N 0 0)(long:∀l:List Bool,5≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows A N 0 0 v w i=0)(hTwo:(2:K)≠0): (word A N [false,true,false,false]) v=(0:W):=by
  have h:=norm_NANNv A N rel long v w hy hTwo
  linear_combination (norm:=module) h

theorem form_NANNw (A N:E)(rel:Relations A N 0 0)(long:∀l:List Bool,5≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows A N 0 0 v w i=0)(hTwo:(2:K)≠0): (word A N [false,true,false,false]) w=(word A N [false,true,true]) w:=by
  have h:=norm_NANNw A N rel long v w hy hTwo
  linear_combination (norm:=module) h

theorem form_NNAAv (A N:E)(rel:Relations A N 0 0)(long:∀l:List Bool,5≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows A N 0 0 v w i=0)(hTwo:(2:K)≠0): (word A N [false,false,true,true]) v=(0:W):=by
  have h:=norm_NNAAv A N rel long v w hy hTwo
  linear_combination (norm:=module) h

theorem form_NNAAw (A N:E)(rel:Relations A N 0 0)(long:∀l:List Bool,5≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows A N 0 0 v w i=0)(hTwo:(2:K)≠0): (word A N [false,false,true,true]) w=(0:W):=by
  have h:=norm_NNAAw A N rel long v w hy hTwo
  linear_combination (norm:=module) h

theorem form_NNANv (A N:E)(rel:Relations A N 0 0)(long:∀l:List Bool,5≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows A N 0 0 v w i=0)(hTwo:(2:K)≠0): (word A N [false,false,true,false]) v=(0:W):=by
  have h:=norm_NNANv A N rel long v w hy hTwo
  linear_combination (norm:=module) h

theorem form_NNANw (A N:E)(rel:Relations A N 0 0)(long:∀l:List Bool,5≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows A N 0 0 v w i=0)(hTwo:(2:K)≠0): (word A N [false,false,true,false]) w=(0:W):=by
  have h:=norm_NNANw A N rel long v w hy hTwo
  linear_combination (norm:=module) h

theorem form_NNNAv (A N:E)(rel:Relations A N 0 0)(long:∀l:List Bool,5≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows A N 0 0 v w i=0)(hTwo:(2:K)≠0): (word A N [false,false,false,true]) v=(0:W):=by
  have h:=norm_NNNAv A N rel long v w hy hTwo
  linear_combination (norm:=module) h

theorem form_NNNAw (A N:E)(rel:Relations A N 0 0)(long:∀l:List Bool,5≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows A N 0 0 v w i=0)(hTwo:(2:K)≠0): (word A N [false,false,false,true]) w=(0:W):=by
  have h:=norm_NNNAw A N rel long v w hy hTwo
  linear_combination (norm:=module) h

theorem form_NNNNv (A N:E)(rel:Relations A N 0 0)(long:∀l:List Bool,5≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows A N 0 0 v w i=0)(hTwo:(2:K)≠0): (word A N [false,false,false,false]) v=(0:W):=by
  have h:=norm_NNNNv A N rel long v w hy hTwo
  linear_combination (norm:=module) h

theorem form_NNNNw (A N:E)(rel:Relations A N 0 0)(long:∀l:List Bool,5≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows A N 0 0 v w i=0)(hTwo:(2:K)≠0): (word A N [false,false,false,false]) w=(0:W):=by
  have h:=norm_NNNNw A N rel long v w hy hTwo
  linear_combination (norm:=module) h

theorem form_AAAv (A N:E)(rel:Relations A N 0 0)(long:∀l:List Bool,5≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows A N 0 0 v w i=0)(hTwo:(2:K)≠0): (word A N [true,true,true]) v=(0:W):=by
  have h:=norm_AAAv A N rel long v w hy hTwo
  linear_combination (norm:=module) h

theorem form_AAAw (A N:E)(rel:Relations A N 0 0)(long:∀l:List Bool,5≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows A N 0 0 v w i=0)(hTwo:(2:K)≠0): (word A N [true,true,true]) w=(0:W):=by
  have h:=norm_AAAw A N rel long v w hy hTwo
  have hh:(2:K) • ((word A N [true,true,true]) w)=0:=by linear_combination (norm:=module) h
  exact (smul_eq_zero.mp hh).resolve_left hTwo

theorem form_AANv (A N:E)(rel:Relations A N 0 0)(long:∀l:List Bool,5≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows A N 0 0 v w i=0)(hTwo:(2:K)≠0): (word A N [true,true,false]) v=(-1:K) • ((word A N [true,true]) w):=by
  have h:=norm_AANv A N rel long v w hy hTwo
  linear_combination (norm:=module) h

theorem form_AANw (A N:E)(rel:Relations A N 0 0)(long:∀l:List Bool,5≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows A N 0 0 v w i=0)(hTwo:(2:K)≠0): (word A N [true,true,false]) w=(0:W):=by
  have h:=norm_AANw A N rel long v w hy hTwo
  linear_combination (norm:=module) h

theorem form_ANAv (A N:E)(rel:Relations A N 0 0)(long:∀l:List Bool,5≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows A N 0 0 v w i=0)(hTwo:(2:K)≠0): (word A N [true,false,true]) v=(word A N [false,true,false]) w:=by
  have h:=norm_ANAv A N rel long v w hy hTwo
  linear_combination (norm:=module) h

theorem form_ANAw (A N:E)(rel:Relations A N 0 0)(long:∀l:List Bool,5≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows A N 0 0 v w i=0)(hTwo:(2:K)≠0): (word A N [true,false,true]) w=(-1:K) • ((word A N [false,true,true]) w):=by
  have h:=norm_ANAw A N rel long v w hy hTwo
  linear_combination (norm:=module) h

theorem form_ANNv (A N:E)(rel:Relations A N 0 0)(long:∀l:List Bool,5≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows A N 0 0 v w i=0)(hTwo:(2:K)≠0): (word A N [true,false,false]) v=(0:W):=by
  have h:=norm_ANNv A N rel long v w hy hTwo
  linear_combination (norm:=module) h

theorem form_ANNw (A N:E)(rel:Relations A N 0 0)(long:∀l:List Bool,5≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows A N 0 0 v w i=0)(hTwo:(2:K)≠0): (word A N [true,false,false]) w=(-1:K) • ((word A N [false,true,false]) w) + (word A N [true,true]) w:=by
  have h:=norm_ANNw A N rel long v w hy hTwo
  linear_combination (norm:=module) h

theorem form_NAAv (A N:E)(rel:Relations A N 0 0)(long:∀l:List Bool,5≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows A N 0 0 v w i=0)(hTwo:(2:K)≠0): (word A N [false,true,true]) v=(-1:K) • ((word A N [false,true,false]) w):=by
  have h:=norm_NAAv A N rel long v w hy hTwo
  linear_combination (norm:=module) h

theorem form_NANv (A N:E)(rel:Relations A N 0 0)(long:∀l:List Bool,5≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows A N 0 0 v w i=0)(hTwo:(2:K)≠0): (word A N [false,true,false]) v=(-1:K) • ((word A N [false,true]) w) + (-1:K) • ((word A N [true,false]) w) + (-1:K) • ((word A N [true,true]) v):=by
  have h:=norm_NANv A N rel long v w hy hTwo
  linear_combination (norm:=module) h

theorem form_NNAv (A N:E)(rel:Relations A N 0 0)(long:∀l:List Bool,5≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows A N 0 0 v w i=0)(hTwo:(2:K)≠0): (word A N [false,false,true]) v=(0:W):=by
  have h:=norm_NNAv A N rel long v w hy hTwo
  linear_combination (norm:=module) h

theorem form_NNAw (A N:E)(rel:Relations A N 0 0)(long:∀l:List Bool,5≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows A N 0 0 v w i=0)(hTwo:(2:K)≠0): (word A N [false,false,true]) w=(0:W):=by
  have h:=norm_NNAw A N rel long v w hy hTwo
  linear_combination (norm:=module) h

theorem form_NNNv (A N:E)(rel:Relations A N 0 0)(long:∀l:List Bool,5≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows A N 0 0 v w i=0)(hTwo:(2:K)≠0): (word A N [false,false,false]) v=(0:W):=by
  have h:=norm_NNNv A N rel long v w hy hTwo
  linear_combination (norm:=module) h

theorem form_NNNw (A N:E)(rel:Relations A N 0 0)(long:∀l:List Bool,5≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows A N 0 0 v w i=0)(hTwo:(2:K)≠0): (word A N [false,false,false]) w=(word A N [false,true]) w + (word A N [true,false]) w + (word A N [true,true]) v:=by
  have h:=norm_NNNw A N rel long v w hy hTwo
  linear_combination (norm:=module) h

end RankFiveQ1MinCentral
