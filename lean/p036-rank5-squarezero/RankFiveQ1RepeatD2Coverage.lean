import RankFiveQ1RepeatD2OpFinal
import RankFiveQ1RepeatD2SourceFinal

noncomputable section
namespace RankFiveQ1RepeatD2Coverage
open RankFiveQ1RepeatD2Cert RankFiveQ1RepeatedFullFacts RankFiveQ1DoubleWord RankFiveQ1RepeatedScale
variable {K W:Type*} [Field K] [AddCommGroup W] [Module K W]
local notation "E" => Module.End K W
theorem operator_all (A N:E)(rel:Relations A N 1 2)
    (long:∀l:List Bool,7≤l.length→word A N l=0) (hTwo:(2:K)≠0)
    (l:List Bool)(hc:3≤l.count true):word A N l=0 := by
  match l with
  | [] => simp at hc
  | [true] => simp at hc
  | [false] => simp at hc
  | [true,true] => simp at hc
  | [true,false] => simp at hc
  | [false,true] => simp at hc
  | [false,false] => simp at hc
  | [true,true,true] => exact op_AAA A N rel long hTwo
  | [true,true,false] => simp at hc
  | [true,false,true] => simp at hc
  | [true,false,false] => simp at hc
  | [false,true,true] => simp at hc
  | [false,true,false] => simp at hc
  | [false,false,true] => simp at hc
  | [false,false,false] => simp at hc
  | [true,true,true,true] =>
    show word A N ([]++([true,true,true]++[true]))=0
    rw [word_append,word_append,op_AAA A N rel long hTwo,zero_mul,mul_zero]
  | [true,true,true,false] =>
    show word A N ([]++([true,true,true]++[false]))=0
    rw [word_append,word_append,op_AAA A N rel long hTwo,zero_mul,mul_zero]
  | [true,true,false,true] => exact op_AANA A N rel long hTwo
  | [true,true,false,false] => simp at hc
  | [true,false,true,true] => exact op_ANAA A N rel long hTwo
  | [true,false,true,false] => simp at hc
  | [true,false,false,true] => simp at hc
  | [true,false,false,false] => simp at hc
  | [false,true,true,true] =>
    show word A N ([false]++([true,true,true]++[]))=0
    rw [word_append,word_append,op_AAA A N rel long hTwo,zero_mul,mul_zero]
  | [false,true,true,false] => simp at hc
  | [false,true,false,true] => simp at hc
  | [false,true,false,false] => simp at hc
  | [false,false,true,true] => simp at hc
  | [false,false,true,false] => simp at hc
  | [false,false,false,true] => simp at hc
  | [false,false,false,false] => simp at hc
  | [true,true,true,true,true] =>
    show word A N ([]++([true,true,true]++[true,true]))=0
    rw [word_append,word_append,op_AAA A N rel long hTwo,zero_mul,mul_zero]
  | [true,true,true,true,false] =>
    show word A N ([]++([true,true,true]++[true,false]))=0
    rw [word_append,word_append,op_AAA A N rel long hTwo,zero_mul,mul_zero]
  | [true,true,true,false,true] =>
    show word A N ([]++([true,true,true]++[false,true]))=0
    rw [word_append,word_append,op_AAA A N rel long hTwo,zero_mul,mul_zero]
  | [true,true,true,false,false] =>
    show word A N ([]++([true,true,true]++[false,false]))=0
    rw [word_append,word_append,op_AAA A N rel long hTwo,zero_mul,mul_zero]
  | [true,true,false,true,true] =>
    show word A N ([]++([true,true,false,true]++[true]))=0
    rw [word_append,word_append,op_AANA A N rel long hTwo,zero_mul,mul_zero]
  | [true,true,false,true,false] =>
    show word A N ([]++([true,true,false,true]++[false]))=0
    rw [word_append,word_append,op_AANA A N rel long hTwo,zero_mul,mul_zero]
  | [true,true,false,false,true] => exact op_AANNA A N rel long hTwo
  | [true,true,false,false,false] => simp at hc
  | [true,false,true,true,true] =>
    show word A N ([true,false]++([true,true,true]++[]))=0
    rw [word_append,word_append,op_AAA A N rel long hTwo,zero_mul,mul_zero]
  | [true,false,true,true,false] =>
    show word A N ([]++([true,false,true,true]++[false]))=0
    rw [word_append,word_append,op_ANAA A N rel long hTwo,zero_mul,mul_zero]
  | [true,false,true,false,true] => exact op_ANANA A N rel long hTwo
  | [true,false,true,false,false] => simp at hc
  | [true,false,false,true,true] => exact op_ANNAA A N rel long hTwo
  | [true,false,false,true,false] => simp at hc
  | [true,false,false,false,true] => simp at hc
  | [true,false,false,false,false] => simp at hc
  | [false,true,true,true,true] =>
    show word A N ([false]++([true,true,true]++[true]))=0
    rw [word_append,word_append,op_AAA A N rel long hTwo,zero_mul,mul_zero]
  | [false,true,true,true,false] =>
    show word A N ([false]++([true,true,true]++[false]))=0
    rw [word_append,word_append,op_AAA A N rel long hTwo,zero_mul,mul_zero]
  | [false,true,true,false,true] =>
    show word A N ([false]++([true,true,false,true]++[]))=0
    rw [word_append,word_append,op_AANA A N rel long hTwo,zero_mul,mul_zero]
  | [false,true,true,false,false] => simp at hc
  | [false,true,false,true,true] =>
    show word A N ([false]++([true,false,true,true]++[]))=0
    rw [word_append,word_append,op_ANAA A N rel long hTwo,zero_mul,mul_zero]
  | [false,true,false,true,false] => simp at hc
  | [false,true,false,false,true] => simp at hc
  | [false,true,false,false,false] => simp at hc
  | [false,false,true,true,true] =>
    show word A N ([false,false]++([true,true,true]++[]))=0
    rw [word_append,word_append,op_AAA A N rel long hTwo,zero_mul,mul_zero]
  | [false,false,true,true,false] => simp at hc
  | [false,false,true,false,true] => simp at hc
  | [false,false,true,false,false] => simp at hc
  | [false,false,false,true,true] => simp at hc
  | [false,false,false,true,false] => simp at hc
  | [false,false,false,false,true] => simp at hc
  | [false,false,false,false,false] => simp at hc
  | [true,true,true,true,true,true] =>
    show word A N ([]++([true,true,true]++[true,true,true]))=0
    rw [word_append,word_append,op_AAA A N rel long hTwo,zero_mul,mul_zero]
  | [true,true,true,true,true,false] =>
    show word A N ([]++([true,true,true]++[true,true,false]))=0
    rw [word_append,word_append,op_AAA A N rel long hTwo,zero_mul,mul_zero]
  | [true,true,true,true,false,true] =>
    show word A N ([]++([true,true,true]++[true,false,true]))=0
    rw [word_append,word_append,op_AAA A N rel long hTwo,zero_mul,mul_zero]
  | [true,true,true,true,false,false] =>
    show word A N ([]++([true,true,true]++[true,false,false]))=0
    rw [word_append,word_append,op_AAA A N rel long hTwo,zero_mul,mul_zero]
  | [true,true,true,false,true,true] =>
    show word A N ([]++([true,true,true]++[false,true,true]))=0
    rw [word_append,word_append,op_AAA A N rel long hTwo,zero_mul,mul_zero]
  | [true,true,true,false,true,false] =>
    show word A N ([]++([true,true,true]++[false,true,false]))=0
    rw [word_append,word_append,op_AAA A N rel long hTwo,zero_mul,mul_zero]
  | [true,true,true,false,false,true] =>
    show word A N ([]++([true,true,true]++[false,false,true]))=0
    rw [word_append,word_append,op_AAA A N rel long hTwo,zero_mul,mul_zero]
  | [true,true,true,false,false,false] =>
    show word A N ([]++([true,true,true]++[false,false,false]))=0
    rw [word_append,word_append,op_AAA A N rel long hTwo,zero_mul,mul_zero]
  | [true,true,false,true,true,true] =>
    show word A N ([true,true,false]++([true,true,true]++[]))=0
    rw [word_append,word_append,op_AAA A N rel long hTwo,zero_mul,mul_zero]
  | [true,true,false,true,true,false] =>
    show word A N ([]++([true,true,false,true]++[true,false]))=0
    rw [word_append,word_append,op_AANA A N rel long hTwo,zero_mul,mul_zero]
  | [true,true,false,true,false,true] =>
    show word A N ([]++([true,true,false,true]++[false,true]))=0
    rw [word_append,word_append,op_AANA A N rel long hTwo,zero_mul,mul_zero]
  | [true,true,false,true,false,false] =>
    show word A N ([]++([true,true,false,true]++[false,false]))=0
    rw [word_append,word_append,op_AANA A N rel long hTwo,zero_mul,mul_zero]
  | [true,true,false,false,true,true] =>
    show word A N ([]++([true,true,false,false,true]++[true]))=0
    rw [word_append,word_append,op_AANNA A N rel long hTwo,zero_mul,mul_zero]
  | [true,true,false,false,true,false] =>
    show word A N ([]++([true,true,false,false,true]++[false]))=0
    rw [word_append,word_append,op_AANNA A N rel long hTwo,zero_mul,mul_zero]
  | [true,true,false,false,false,true] => exact op_AANNNA A N rel long hTwo
  | [true,true,false,false,false,false] => simp at hc
  | [true,false,true,true,true,true] =>
    show word A N ([true,false]++([true,true,true]++[true]))=0
    rw [word_append,word_append,op_AAA A N rel long hTwo,zero_mul,mul_zero]
  | [true,false,true,true,true,false] =>
    show word A N ([true,false]++([true,true,true]++[false]))=0
    rw [word_append,word_append,op_AAA A N rel long hTwo,zero_mul,mul_zero]
  | [true,false,true,true,false,true] =>
    show word A N ([true,false]++([true,true,false,true]++[]))=0
    rw [word_append,word_append,op_AANA A N rel long hTwo,zero_mul,mul_zero]
  | [true,false,true,true,false,false] =>
    show word A N ([]++([true,false,true,true]++[false,false]))=0
    rw [word_append,word_append,op_ANAA A N rel long hTwo,zero_mul,mul_zero]
  | [true,false,true,false,true,true] =>
    show word A N ([true,false]++([true,false,true,true]++[]))=0
    rw [word_append,word_append,op_ANAA A N rel long hTwo,zero_mul,mul_zero]
  | [true,false,true,false,true,false] =>
    show word A N ([]++([true,false,true,false,true]++[false]))=0
    rw [word_append,word_append,op_ANANA A N rel long hTwo,zero_mul,mul_zero]
  | [true,false,true,false,false,true] => exact op_ANANNA A N rel long hTwo
  | [true,false,true,false,false,false] => simp at hc
  | [true,false,false,true,true,true] =>
    show word A N ([true,false,false]++([true,true,true]++[]))=0
    rw [word_append,word_append,op_AAA A N rel long hTwo,zero_mul,mul_zero]
  | [true,false,false,true,true,false] =>
    show word A N ([]++([true,false,false,true,true]++[false]))=0
    rw [word_append,word_append,op_ANNAA A N rel long hTwo,zero_mul,mul_zero]
  | [true,false,false,true,false,true] => exact op_ANNANA A N rel long hTwo
  | [true,false,false,true,false,false] => simp at hc
  | [true,false,false,false,true,true] => exact op_ANNNAA A N rel long hTwo
  | [true,false,false,false,true,false] => simp at hc
  | [true,false,false,false,false,true] => simp at hc
  | [true,false,false,false,false,false] => simp at hc
  | [false,true,true,true,true,true] =>
    show word A N ([false]++([true,true,true]++[true,true]))=0
    rw [word_append,word_append,op_AAA A N rel long hTwo,zero_mul,mul_zero]
  | [false,true,true,true,true,false] =>
    show word A N ([false]++([true,true,true]++[true,false]))=0
    rw [word_append,word_append,op_AAA A N rel long hTwo,zero_mul,mul_zero]
  | [false,true,true,true,false,true] =>
    show word A N ([false]++([true,true,true]++[false,true]))=0
    rw [word_append,word_append,op_AAA A N rel long hTwo,zero_mul,mul_zero]
  | [false,true,true,true,false,false] =>
    show word A N ([false]++([true,true,true]++[false,false]))=0
    rw [word_append,word_append,op_AAA A N rel long hTwo,zero_mul,mul_zero]
  | [false,true,true,false,true,true] =>
    show word A N ([false]++([true,true,false,true]++[true]))=0
    rw [word_append,word_append,op_AANA A N rel long hTwo,zero_mul,mul_zero]
  | [false,true,true,false,true,false] =>
    show word A N ([false]++([true,true,false,true]++[false]))=0
    rw [word_append,word_append,op_AANA A N rel long hTwo,zero_mul,mul_zero]
  | [false,true,true,false,false,true] =>
    show word A N ([false]++([true,true,false,false,true]++[]))=0
    rw [word_append,word_append,op_AANNA A N rel long hTwo,zero_mul,mul_zero]
  | [false,true,true,false,false,false] => simp at hc
  | [false,true,false,true,true,true] =>
    show word A N ([false,true,false]++([true,true,true]++[]))=0
    rw [word_append,word_append,op_AAA A N rel long hTwo,zero_mul,mul_zero]
  | [false,true,false,true,true,false] =>
    show word A N ([false]++([true,false,true,true]++[false]))=0
    rw [word_append,word_append,op_ANAA A N rel long hTwo,zero_mul,mul_zero]
  | [false,true,false,true,false,true] =>
    show word A N ([false]++([true,false,true,false,true]++[]))=0
    rw [word_append,word_append,op_ANANA A N rel long hTwo,zero_mul,mul_zero]
  | [false,true,false,true,false,false] => simp at hc
  | [false,true,false,false,true,true] =>
    show word A N ([false]++([true,false,false,true,true]++[]))=0
    rw [word_append,word_append,op_ANNAA A N rel long hTwo,zero_mul,mul_zero]
  | [false,true,false,false,true,false] => simp at hc
  | [false,true,false,false,false,true] => simp at hc
  | [false,true,false,false,false,false] => simp at hc
  | [false,false,true,true,true,true] =>
    show word A N ([false,false]++([true,true,true]++[true]))=0
    rw [word_append,word_append,op_AAA A N rel long hTwo,zero_mul,mul_zero]
  | [false,false,true,true,true,false] =>
    show word A N ([false,false]++([true,true,true]++[false]))=0
    rw [word_append,word_append,op_AAA A N rel long hTwo,zero_mul,mul_zero]
  | [false,false,true,true,false,true] =>
    show word A N ([false,false]++([true,true,false,true]++[]))=0
    rw [word_append,word_append,op_AANA A N rel long hTwo,zero_mul,mul_zero]
  | [false,false,true,true,false,false] => simp at hc
  | [false,false,true,false,true,true] =>
    show word A N ([false,false]++([true,false,true,true]++[]))=0
    rw [word_append,word_append,op_ANAA A N rel long hTwo,zero_mul,mul_zero]
  | [false,false,true,false,true,false] => simp at hc
  | [false,false,true,false,false,true] => simp at hc
  | [false,false,true,false,false,false] => simp at hc
  | [false,false,false,true,true,true] =>
    show word A N ([false,false,false]++([true,true,true]++[]))=0
    rw [word_append,word_append,op_AAA A N rel long hTwo,zero_mul,mul_zero]
  | [false,false,false,true,true,false] => simp at hc
  | [false,false,false,true,false,true] => simp at hc
  | [false,false,false,true,false,false] => simp at hc
  | [false,false,false,false,true,true] => simp at hc
  | [false,false,false,false,true,false] => simp at hc
  | [false,false,false,false,false,true] => simp at hc
  | [false,false,false,false,false,false] => simp at hc
  | a::b::c::d::e::f::g::t => exact long _ (by simp)

theorem source_all (A N:E)(rel:Relations A N 1 2)
    (long:∀l:List Bool,7≤l.length→word A N l=0) (v w:W)(hy:∀i:Fin 6,seedRows2 A N 2 (2) v w i=0)
    (hTwo:(2:K)≠0)(l:List Bool)(hc:2≤l.count true):word A N l w=0 := by
  match l with
  | [] => simp at hc
  | [true] => simp at hc
  | [false] => simp at hc
  | [true,true] => exact source_AA A N rel long v w hy hTwo
  | [true,false] => simp at hc
  | [false,true] => simp at hc
  | [false,false] => simp at hc
  | [true,true,true] =>
    show word A N ([true]++[true,true]) w=0
    rw [word_append]
    change word A N [true] (word A N [true,true] w)=0
    rw [source_AA A N rel long v w hy hTwo,map_zero]
  | [true,true,false] => exact source_AAN A N rel long v w hy hTwo
  | [true,false,true] => exact source_ANA A N rel long v w hy hTwo
  | [true,false,false] => simp at hc
  | [false,true,true] =>
    show word A N ([false]++[true,true]) w=0
    rw [word_append]
    change word A N [false] (word A N [true,true] w)=0
    rw [source_AA A N rel long v w hy hTwo,map_zero]
  | [false,true,false] => simp at hc
  | [false,false,true] => simp at hc
  | [false,false,false] => simp at hc
  | [true,true,true,true] =>
    show word A N ([true,true]++[true,true]) w=0
    rw [word_append]
    change word A N [true,true] (word A N [true,true] w)=0
    rw [source_AA A N rel long v w hy hTwo,map_zero]
  | [true,true,true,false] =>
    show word A N ([true]++[true,true,false]) w=0
    rw [word_append]
    change word A N [true] (word A N [true,true,false] w)=0
    rw [source_AAN A N rel long v w hy hTwo,map_zero]
  | [true,true,false,true] =>
    show word A N ([true]++[true,false,true]) w=0
    rw [word_append]
    change word A N [true] (word A N [true,false,true] w)=0
    rw [source_ANA A N rel long v w hy hTwo,map_zero]
  | [true,true,false,false] => exact source_AANN A N rel long v w hy hTwo
  | [true,false,true,true] =>
    show word A N ([true,false]++[true,true]) w=0
    rw [word_append]
    change word A N [true,false] (word A N [true,true] w)=0
    rw [source_AA A N rel long v w hy hTwo,map_zero]
  | [true,false,true,false] => exact source_ANAN A N rel long v w hy hTwo
  | [true,false,false,true] => exact source_ANNA A N rel long v w hy hTwo
  | [true,false,false,false] => simp at hc
  | [false,true,true,true] =>
    show word A N ([false,true]++[true,true]) w=0
    rw [word_append]
    change word A N [false,true] (word A N [true,true] w)=0
    rw [source_AA A N rel long v w hy hTwo,map_zero]
  | [false,true,true,false] =>
    show word A N ([false]++[true,true,false]) w=0
    rw [word_append]
    change word A N [false] (word A N [true,true,false] w)=0
    rw [source_AAN A N rel long v w hy hTwo,map_zero]
  | [false,true,false,true] =>
    show word A N ([false]++[true,false,true]) w=0
    rw [word_append]
    change word A N [false] (word A N [true,false,true] w)=0
    rw [source_ANA A N rel long v w hy hTwo,map_zero]
  | [false,true,false,false] => simp at hc
  | [false,false,true,true] =>
    show word A N ([false,false]++[true,true]) w=0
    rw [word_append]
    change word A N [false,false] (word A N [true,true] w)=0
    rw [source_AA A N rel long v w hy hTwo,map_zero]
  | [false,false,true,false] => simp at hc
  | [false,false,false,true] => simp at hc
  | [false,false,false,false] => simp at hc
  | [true,true,true,true,true] =>
    show word A N ([true,true,true]++[true,true]) w=0
    rw [word_append]
    change word A N [true,true,true] (word A N [true,true] w)=0
    rw [source_AA A N rel long v w hy hTwo,map_zero]
  | [true,true,true,true,false] =>
    show word A N ([true,true]++[true,true,false]) w=0
    rw [word_append]
    change word A N [true,true] (word A N [true,true,false] w)=0
    rw [source_AAN A N rel long v w hy hTwo,map_zero]
  | [true,true,true,false,true] =>
    show word A N ([true,true]++[true,false,true]) w=0
    rw [word_append]
    change word A N [true,true] (word A N [true,false,true] w)=0
    rw [source_ANA A N rel long v w hy hTwo,map_zero]
  | [true,true,true,false,false] =>
    show word A N ([true]++[true,true,false,false]) w=0
    rw [word_append]
    change word A N [true] (word A N [true,true,false,false] w)=0
    rw [source_AANN A N rel long v w hy hTwo,map_zero]
  | [true,true,false,true,true] =>
    show word A N ([true,true,false]++[true,true]) w=0
    rw [word_append]
    change word A N [true,true,false] (word A N [true,true] w)=0
    rw [source_AA A N rel long v w hy hTwo,map_zero]
  | [true,true,false,true,false] =>
    show word A N ([true]++[true,false,true,false]) w=0
    rw [word_append]
    change word A N [true] (word A N [true,false,true,false] w)=0
    rw [source_ANAN A N rel long v w hy hTwo,map_zero]
  | [true,true,false,false,true] =>
    show word A N ([true]++[true,false,false,true]) w=0
    rw [word_append]
    change word A N [true] (word A N [true,false,false,true] w)=0
    rw [source_ANNA A N rel long v w hy hTwo,map_zero]
  | [true,true,false,false,false] => exact source_AANNN A N rel long v w hy hTwo
  | [true,false,true,true,true] =>
    show word A N ([true,false,true]++[true,true]) w=0
    rw [word_append]
    change word A N [true,false,true] (word A N [true,true] w)=0
    rw [source_AA A N rel long v w hy hTwo,map_zero]
  | [true,false,true,true,false] =>
    show word A N ([true,false]++[true,true,false]) w=0
    rw [word_append]
    change word A N [true,false] (word A N [true,true,false] w)=0
    rw [source_AAN A N rel long v w hy hTwo,map_zero]
  | [true,false,true,false,true] =>
    show word A N ([true,false]++[true,false,true]) w=0
    rw [word_append]
    change word A N [true,false] (word A N [true,false,true] w)=0
    rw [source_ANA A N rel long v w hy hTwo,map_zero]
  | [true,false,true,false,false] => exact source_ANANN A N rel long v w hy hTwo
  | [true,false,false,true,true] =>
    show word A N ([true,false,false]++[true,true]) w=0
    rw [word_append]
    change word A N [true,false,false] (word A N [true,true] w)=0
    rw [source_AA A N rel long v w hy hTwo,map_zero]
  | [true,false,false,true,false] => exact source_ANNAN A N rel long v w hy hTwo
  | [true,false,false,false,true] => exact source_ANNNA A N rel long v w hy hTwo
  | [true,false,false,false,false] => simp at hc
  | [false,true,true,true,true] =>
    show word A N ([false,true,true]++[true,true]) w=0
    rw [word_append]
    change word A N [false,true,true] (word A N [true,true] w)=0
    rw [source_AA A N rel long v w hy hTwo,map_zero]
  | [false,true,true,true,false] =>
    show word A N ([false,true]++[true,true,false]) w=0
    rw [word_append]
    change word A N [false,true] (word A N [true,true,false] w)=0
    rw [source_AAN A N rel long v w hy hTwo,map_zero]
  | [false,true,true,false,true] =>
    show word A N ([false,true]++[true,false,true]) w=0
    rw [word_append]
    change word A N [false,true] (word A N [true,false,true] w)=0
    rw [source_ANA A N rel long v w hy hTwo,map_zero]
  | [false,true,true,false,false] =>
    show word A N ([false]++[true,true,false,false]) w=0
    rw [word_append]
    change word A N [false] (word A N [true,true,false,false] w)=0
    rw [source_AANN A N rel long v w hy hTwo,map_zero]
  | [false,true,false,true,true] =>
    show word A N ([false,true,false]++[true,true]) w=0
    rw [word_append]
    change word A N [false,true,false] (word A N [true,true] w)=0
    rw [source_AA A N rel long v w hy hTwo,map_zero]
  | [false,true,false,true,false] =>
    show word A N ([false]++[true,false,true,false]) w=0
    rw [word_append]
    change word A N [false] (word A N [true,false,true,false] w)=0
    rw [source_ANAN A N rel long v w hy hTwo,map_zero]
  | [false,true,false,false,true] =>
    show word A N ([false]++[true,false,false,true]) w=0
    rw [word_append]
    change word A N [false] (word A N [true,false,false,true] w)=0
    rw [source_ANNA A N rel long v w hy hTwo,map_zero]
  | [false,true,false,false,false] => simp at hc
  | [false,false,true,true,true] =>
    show word A N ([false,false,true]++[true,true]) w=0
    rw [word_append]
    change word A N [false,false,true] (word A N [true,true] w)=0
    rw [source_AA A N rel long v w hy hTwo,map_zero]
  | [false,false,true,true,false] =>
    show word A N ([false,false]++[true,true,false]) w=0
    rw [word_append]
    change word A N [false,false] (word A N [true,true,false] w)=0
    rw [source_AAN A N rel long v w hy hTwo,map_zero]
  | [false,false,true,false,true] =>
    show word A N ([false,false]++[true,false,true]) w=0
    rw [word_append]
    change word A N [false,false] (word A N [true,false,true] w)=0
    rw [source_ANA A N rel long v w hy hTwo,map_zero]
  | [false,false,true,false,false] => simp at hc
  | [false,false,false,true,true] =>
    show word A N ([false,false,false]++[true,true]) w=0
    rw [word_append]
    change word A N [false,false,false] (word A N [true,true] w)=0
    rw [source_AA A N rel long v w hy hTwo,map_zero]
  | [false,false,false,true,false] => simp at hc
  | [false,false,false,false,true] => simp at hc
  | [false,false,false,false,false] => simp at hc
  | [true,true,true,true,true,true] =>
    show word A N ([true,true,true,true]++[true,true]) w=0
    rw [word_append]
    change word A N [true,true,true,true] (word A N [true,true] w)=0
    rw [source_AA A N rel long v w hy hTwo,map_zero]
  | [true,true,true,true,true,false] =>
    show word A N ([true,true,true]++[true,true,false]) w=0
    rw [word_append]
    change word A N [true,true,true] (word A N [true,true,false] w)=0
    rw [source_AAN A N rel long v w hy hTwo,map_zero]
  | [true,true,true,true,false,true] =>
    show word A N ([true,true,true]++[true,false,true]) w=0
    rw [word_append]
    change word A N [true,true,true] (word A N [true,false,true] w)=0
    rw [source_ANA A N rel long v w hy hTwo,map_zero]
  | [true,true,true,true,false,false] =>
    show word A N ([true,true]++[true,true,false,false]) w=0
    rw [word_append]
    change word A N [true,true] (word A N [true,true,false,false] w)=0
    rw [source_AANN A N rel long v w hy hTwo,map_zero]
  | [true,true,true,false,true,true] =>
    show word A N ([true,true,true,false]++[true,true]) w=0
    rw [word_append]
    change word A N [true,true,true,false] (word A N [true,true] w)=0
    rw [source_AA A N rel long v w hy hTwo,map_zero]
  | [true,true,true,false,true,false] =>
    show word A N ([true,true]++[true,false,true,false]) w=0
    rw [word_append]
    change word A N [true,true] (word A N [true,false,true,false] w)=0
    rw [source_ANAN A N rel long v w hy hTwo,map_zero]
  | [true,true,true,false,false,true] =>
    show word A N ([true,true]++[true,false,false,true]) w=0
    rw [word_append]
    change word A N [true,true] (word A N [true,false,false,true] w)=0
    rw [source_ANNA A N rel long v w hy hTwo,map_zero]
  | [true,true,true,false,false,false] =>
    show word A N ([true]++[true,true,false,false,false]) w=0
    rw [word_append]
    change word A N [true] (word A N [true,true,false,false,false] w)=0
    rw [source_AANNN A N rel long v w hy hTwo,map_zero]
  | [true,true,false,true,true,true] =>
    show word A N ([true,true,false,true]++[true,true]) w=0
    rw [word_append]
    change word A N [true,true,false,true] (word A N [true,true] w)=0
    rw [source_AA A N rel long v w hy hTwo,map_zero]
  | [true,true,false,true,true,false] =>
    show word A N ([true,true,false]++[true,true,false]) w=0
    rw [word_append]
    change word A N [true,true,false] (word A N [true,true,false] w)=0
    rw [source_AAN A N rel long v w hy hTwo,map_zero]
  | [true,true,false,true,false,true] =>
    show word A N ([true,true,false]++[true,false,true]) w=0
    rw [word_append]
    change word A N [true,true,false] (word A N [true,false,true] w)=0
    rw [source_ANA A N rel long v w hy hTwo,map_zero]
  | [true,true,false,true,false,false] =>
    show word A N ([true]++[true,false,true,false,false]) w=0
    rw [word_append]
    change word A N [true] (word A N [true,false,true,false,false] w)=0
    rw [source_ANANN A N rel long v w hy hTwo,map_zero]
  | [true,true,false,false,true,true] =>
    show word A N ([true,true,false,false]++[true,true]) w=0
    rw [word_append]
    change word A N [true,true,false,false] (word A N [true,true] w)=0
    rw [source_AA A N rel long v w hy hTwo,map_zero]
  | [true,true,false,false,true,false] =>
    show word A N ([true]++[true,false,false,true,false]) w=0
    rw [word_append]
    change word A N [true] (word A N [true,false,false,true,false] w)=0
    rw [source_ANNAN A N rel long v w hy hTwo,map_zero]
  | [true,true,false,false,false,true] =>
    show word A N ([true]++[true,false,false,false,true]) w=0
    rw [word_append]
    change word A N [true] (word A N [true,false,false,false,true] w)=0
    rw [source_ANNNA A N rel long v w hy hTwo,map_zero]
  | [true,true,false,false,false,false] => exact source_AANNNN A N rel long v w hy hTwo
  | [true,false,true,true,true,true] =>
    show word A N ([true,false,true,true]++[true,true]) w=0
    rw [word_append]
    change word A N [true,false,true,true] (word A N [true,true] w)=0
    rw [source_AA A N rel long v w hy hTwo,map_zero]
  | [true,false,true,true,true,false] =>
    show word A N ([true,false,true]++[true,true,false]) w=0
    rw [word_append]
    change word A N [true,false,true] (word A N [true,true,false] w)=0
    rw [source_AAN A N rel long v w hy hTwo,map_zero]
  | [true,false,true,true,false,true] =>
    show word A N ([true,false,true]++[true,false,true]) w=0
    rw [word_append]
    change word A N [true,false,true] (word A N [true,false,true] w)=0
    rw [source_ANA A N rel long v w hy hTwo,map_zero]
  | [true,false,true,true,false,false] =>
    show word A N ([true,false]++[true,true,false,false]) w=0
    rw [word_append]
    change word A N [true,false] (word A N [true,true,false,false] w)=0
    rw [source_AANN A N rel long v w hy hTwo,map_zero]
  | [true,false,true,false,true,true] =>
    show word A N ([true,false,true,false]++[true,true]) w=0
    rw [word_append]
    change word A N [true,false,true,false] (word A N [true,true] w)=0
    rw [source_AA A N rel long v w hy hTwo,map_zero]
  | [true,false,true,false,true,false] =>
    show word A N ([true,false]++[true,false,true,false]) w=0
    rw [word_append]
    change word A N [true,false] (word A N [true,false,true,false] w)=0
    rw [source_ANAN A N rel long v w hy hTwo,map_zero]
  | [true,false,true,false,false,true] =>
    show word A N ([true,false]++[true,false,false,true]) w=0
    rw [word_append]
    change word A N [true,false] (word A N [true,false,false,true] w)=0
    rw [source_ANNA A N rel long v w hy hTwo,map_zero]
  | [true,false,true,false,false,false] => exact source_ANANNN A N rel long v w hy hTwo
  | [true,false,false,true,true,true] =>
    show word A N ([true,false,false,true]++[true,true]) w=0
    rw [word_append]
    change word A N [true,false,false,true] (word A N [true,true] w)=0
    rw [source_AA A N rel long v w hy hTwo,map_zero]
  | [true,false,false,true,true,false] =>
    show word A N ([true,false,false]++[true,true,false]) w=0
    rw [word_append]
    change word A N [true,false,false] (word A N [true,true,false] w)=0
    rw [source_AAN A N rel long v w hy hTwo,map_zero]
  | [true,false,false,true,false,true] =>
    show word A N ([true,false,false]++[true,false,true]) w=0
    rw [word_append]
    change word A N [true,false,false] (word A N [true,false,true] w)=0
    rw [source_ANA A N rel long v w hy hTwo,map_zero]
  | [true,false,false,true,false,false] => exact source_ANNANN A N rel long v w hy hTwo
  | [true,false,false,false,true,true] =>
    show word A N ([true,false,false,false]++[true,true]) w=0
    rw [word_append]
    change word A N [true,false,false,false] (word A N [true,true] w)=0
    rw [source_AA A N rel long v w hy hTwo,map_zero]
  | [true,false,false,false,true,false] => exact source_ANNNAN A N rel long v w hy hTwo
  | [true,false,false,false,false,true] => exact source_ANNNNA A N rel long v w hy hTwo
  | [true,false,false,false,false,false] => simp at hc
  | [false,true,true,true,true,true] =>
    show word A N ([false,true,true,true]++[true,true]) w=0
    rw [word_append]
    change word A N [false,true,true,true] (word A N [true,true] w)=0
    rw [source_AA A N rel long v w hy hTwo,map_zero]
  | [false,true,true,true,true,false] =>
    show word A N ([false,true,true]++[true,true,false]) w=0
    rw [word_append]
    change word A N [false,true,true] (word A N [true,true,false] w)=0
    rw [source_AAN A N rel long v w hy hTwo,map_zero]
  | [false,true,true,true,false,true] =>
    show word A N ([false,true,true]++[true,false,true]) w=0
    rw [word_append]
    change word A N [false,true,true] (word A N [true,false,true] w)=0
    rw [source_ANA A N rel long v w hy hTwo,map_zero]
  | [false,true,true,true,false,false] =>
    show word A N ([false,true]++[true,true,false,false]) w=0
    rw [word_append]
    change word A N [false,true] (word A N [true,true,false,false] w)=0
    rw [source_AANN A N rel long v w hy hTwo,map_zero]
  | [false,true,true,false,true,true] =>
    show word A N ([false,true,true,false]++[true,true]) w=0
    rw [word_append]
    change word A N [false,true,true,false] (word A N [true,true] w)=0
    rw [source_AA A N rel long v w hy hTwo,map_zero]
  | [false,true,true,false,true,false] =>
    show word A N ([false,true]++[true,false,true,false]) w=0
    rw [word_append]
    change word A N [false,true] (word A N [true,false,true,false] w)=0
    rw [source_ANAN A N rel long v w hy hTwo,map_zero]
  | [false,true,true,false,false,true] =>
    show word A N ([false,true]++[true,false,false,true]) w=0
    rw [word_append]
    change word A N [false,true] (word A N [true,false,false,true] w)=0
    rw [source_ANNA A N rel long v w hy hTwo,map_zero]
  | [false,true,true,false,false,false] =>
    show word A N ([false]++[true,true,false,false,false]) w=0
    rw [word_append]
    change word A N [false] (word A N [true,true,false,false,false] w)=0
    rw [source_AANNN A N rel long v w hy hTwo,map_zero]
  | [false,true,false,true,true,true] =>
    show word A N ([false,true,false,true]++[true,true]) w=0
    rw [word_append]
    change word A N [false,true,false,true] (word A N [true,true] w)=0
    rw [source_AA A N rel long v w hy hTwo,map_zero]
  | [false,true,false,true,true,false] =>
    show word A N ([false,true,false]++[true,true,false]) w=0
    rw [word_append]
    change word A N [false,true,false] (word A N [true,true,false] w)=0
    rw [source_AAN A N rel long v w hy hTwo,map_zero]
  | [false,true,false,true,false,true] =>
    show word A N ([false,true,false]++[true,false,true]) w=0
    rw [word_append]
    change word A N [false,true,false] (word A N [true,false,true] w)=0
    rw [source_ANA A N rel long v w hy hTwo,map_zero]
  | [false,true,false,true,false,false] =>
    show word A N ([false]++[true,false,true,false,false]) w=0
    rw [word_append]
    change word A N [false] (word A N [true,false,true,false,false] w)=0
    rw [source_ANANN A N rel long v w hy hTwo,map_zero]
  | [false,true,false,false,true,true] =>
    show word A N ([false,true,false,false]++[true,true]) w=0
    rw [word_append]
    change word A N [false,true,false,false] (word A N [true,true] w)=0
    rw [source_AA A N rel long v w hy hTwo,map_zero]
  | [false,true,false,false,true,false] =>
    show word A N ([false]++[true,false,false,true,false]) w=0
    rw [word_append]
    change word A N [false] (word A N [true,false,false,true,false] w)=0
    rw [source_ANNAN A N rel long v w hy hTwo,map_zero]
  | [false,true,false,false,false,true] =>
    show word A N ([false]++[true,false,false,false,true]) w=0
    rw [word_append]
    change word A N [false] (word A N [true,false,false,false,true] w)=0
    rw [source_ANNNA A N rel long v w hy hTwo,map_zero]
  | [false,true,false,false,false,false] => simp at hc
  | [false,false,true,true,true,true] =>
    show word A N ([false,false,true,true]++[true,true]) w=0
    rw [word_append]
    change word A N [false,false,true,true] (word A N [true,true] w)=0
    rw [source_AA A N rel long v w hy hTwo,map_zero]
  | [false,false,true,true,true,false] =>
    show word A N ([false,false,true]++[true,true,false]) w=0
    rw [word_append]
    change word A N [false,false,true] (word A N [true,true,false] w)=0
    rw [source_AAN A N rel long v w hy hTwo,map_zero]
  | [false,false,true,true,false,true] =>
    show word A N ([false,false,true]++[true,false,true]) w=0
    rw [word_append]
    change word A N [false,false,true] (word A N [true,false,true] w)=0
    rw [source_ANA A N rel long v w hy hTwo,map_zero]
  | [false,false,true,true,false,false] =>
    show word A N ([false,false]++[true,true,false,false]) w=0
    rw [word_append]
    change word A N [false,false] (word A N [true,true,false,false] w)=0
    rw [source_AANN A N rel long v w hy hTwo,map_zero]
  | [false,false,true,false,true,true] =>
    show word A N ([false,false,true,false]++[true,true]) w=0
    rw [word_append]
    change word A N [false,false,true,false] (word A N [true,true] w)=0
    rw [source_AA A N rel long v w hy hTwo,map_zero]
  | [false,false,true,false,true,false] =>
    show word A N ([false,false]++[true,false,true,false]) w=0
    rw [word_append]
    change word A N [false,false] (word A N [true,false,true,false] w)=0
    rw [source_ANAN A N rel long v w hy hTwo,map_zero]
  | [false,false,true,false,false,true] =>
    show word A N ([false,false]++[true,false,false,true]) w=0
    rw [word_append]
    change word A N [false,false] (word A N [true,false,false,true] w)=0
    rw [source_ANNA A N rel long v w hy hTwo,map_zero]
  | [false,false,true,false,false,false] => simp at hc
  | [false,false,false,true,true,true] =>
    show word A N ([false,false,false,true]++[true,true]) w=0
    rw [word_append]
    change word A N [false,false,false,true] (word A N [true,true] w)=0
    rw [source_AA A N rel long v w hy hTwo,map_zero]
  | [false,false,false,true,true,false] =>
    show word A N ([false,false,false]++[true,true,false]) w=0
    rw [word_append]
    change word A N [false,false,false] (word A N [true,true,false] w)=0
    rw [source_AAN A N rel long v w hy hTwo,map_zero]
  | [false,false,false,true,false,true] =>
    show word A N ([false,false,false]++[true,false,true]) w=0
    rw [word_append]
    change word A N [false,false,false] (word A N [true,false,true] w)=0
    rw [source_ANA A N rel long v w hy hTwo,map_zero]
  | [false,false,false,true,false,false] => simp at hc
  | [false,false,false,false,true,true] =>
    show word A N ([false,false,false,false]++[true,true]) w=0
    rw [word_append]
    change word A N [false,false,false,false] (word A N [true,true] w)=0
    rw [source_AA A N rel long v w hy hTwo,map_zero]
  | [false,false,false,false,true,false] => simp at hc
  | [false,false,false,false,false,true] => simp at hc
  | [false,false,false,false,false,false] => simp at hc
  | a::b::c::d::e::f::g::t => rw [long _ (by simp),LinearMap.zero_apply]

#print axioms operator_all
#print axioms source_all
end RankFiveQ1RepeatD2Coverage
