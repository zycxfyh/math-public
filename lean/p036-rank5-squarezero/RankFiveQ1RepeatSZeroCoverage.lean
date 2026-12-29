import RankFiveQ1RepeatSZeroOp1
import RankFiveQ1RepeatSZeroOp2
import RankFiveQ1RepeatSZeroSourceFinal

noncomputable section
namespace RankFiveQ1RepeatSZeroCoverage
open RankFiveQ1RepeatSZeroCert RankFiveQ1RepeatedFullFacts RankFiveQ1DoubleWord 
variable {K W:Type*} [Field K] [AddCommGroup W] [Module K W]
local notation "E" => Module.End K W
theorem operator_all (A N:E)(rel:Relations A N 0 0)
    (long:∀l:List Bool,7≤l.length→word A N l=0) (hTwo:(2:K)≠0)
    (l:List Bool)(hc:4≤l.count true):word A N l=0 := by
  match l with
  | [] => simp at hc
  | [true] => simp at hc
  | [false] => simp at hc
  | [true,true] => simp at hc
  | [true,false] => simp at hc
  | [false,true] => simp at hc
  | [false,false] => simp at hc
  | [true,true,true] => simp at hc
  | [true,true,false] => simp at hc
  | [true,false,true] => simp at hc
  | [true,false,false] => simp at hc
  | [false,true,true] => simp at hc
  | [false,true,false] => simp at hc
  | [false,false,true] => simp at hc
  | [false,false,false] => simp at hc
  | [true,true,true,true] => exact op_AAAA A N rel long hTwo
  | [true,true,true,false] => simp at hc
  | [true,true,false,true] => simp at hc
  | [true,true,false,false] => simp at hc
  | [true,false,true,true] => simp at hc
  | [true,false,true,false] => simp at hc
  | [true,false,false,true] => simp at hc
  | [true,false,false,false] => simp at hc
  | [false,true,true,true] => simp at hc
  | [false,true,true,false] => simp at hc
  | [false,true,false,true] => simp at hc
  | [false,true,false,false] => simp at hc
  | [false,false,true,true] => simp at hc
  | [false,false,true,false] => simp at hc
  | [false,false,false,true] => simp at hc
  | [false,false,false,false] => simp at hc
  | [true,true,true,true,true] =>
    show word A N ([]++([true,true,true,true]++[true]))=0
    rw [word_append,word_append,op_AAAA A N rel long hTwo,zero_mul,mul_zero]
  | [true,true,true,true,false] =>
    show word A N ([]++([true,true,true,true]++[false]))=0
    rw [word_append,word_append,op_AAAA A N rel long hTwo,zero_mul,mul_zero]
  | [true,true,true,false,true] => exact op_AAANA A N rel long hTwo
  | [true,true,true,false,false] => simp at hc
  | [true,true,false,true,true] => exact op_AANAA A N rel long hTwo
  | [true,true,false,true,false] => simp at hc
  | [true,true,false,false,true] => simp at hc
  | [true,true,false,false,false] => simp at hc
  | [true,false,true,true,true] => exact op_ANAAA A N rel long hTwo
  | [true,false,true,true,false] => simp at hc
  | [true,false,true,false,true] => simp at hc
  | [true,false,true,false,false] => simp at hc
  | [true,false,false,true,true] => simp at hc
  | [true,false,false,true,false] => simp at hc
  | [true,false,false,false,true] => simp at hc
  | [true,false,false,false,false] => simp at hc
  | [false,true,true,true,true] =>
    show word A N ([false]++([true,true,true,true]++[]))=0
    rw [word_append,word_append,op_AAAA A N rel long hTwo,zero_mul,mul_zero]
  | [false,true,true,true,false] => simp at hc
  | [false,true,true,false,true] => simp at hc
  | [false,true,true,false,false] => simp at hc
  | [false,true,false,true,true] => simp at hc
  | [false,true,false,true,false] => simp at hc
  | [false,true,false,false,true] => simp at hc
  | [false,true,false,false,false] => simp at hc
  | [false,false,true,true,true] => simp at hc
  | [false,false,true,true,false] => simp at hc
  | [false,false,true,false,true] => simp at hc
  | [false,false,true,false,false] => simp at hc
  | [false,false,false,true,true] => simp at hc
  | [false,false,false,true,false] => simp at hc
  | [false,false,false,false,true] => simp at hc
  | [false,false,false,false,false] => simp at hc
  | [true,true,true,true,true,true] =>
    show word A N ([]++([true,true,true,true]++[true,true]))=0
    rw [word_append,word_append,op_AAAA A N rel long hTwo,zero_mul,mul_zero]
  | [true,true,true,true,true,false] =>
    show word A N ([]++([true,true,true,true]++[true,false]))=0
    rw [word_append,word_append,op_AAAA A N rel long hTwo,zero_mul,mul_zero]
  | [true,true,true,true,false,true] =>
    show word A N ([]++([true,true,true,true]++[false,true]))=0
    rw [word_append,word_append,op_AAAA A N rel long hTwo,zero_mul,mul_zero]
  | [true,true,true,true,false,false] =>
    show word A N ([]++([true,true,true,true]++[false,false]))=0
    rw [word_append,word_append,op_AAAA A N rel long hTwo,zero_mul,mul_zero]
  | [true,true,true,false,true,true] =>
    show word A N ([]++([true,true,true,false,true]++[true]))=0
    rw [word_append,word_append,op_AAANA A N rel long hTwo,zero_mul,mul_zero]
  | [true,true,true,false,true,false] =>
    show word A N ([]++([true,true,true,false,true]++[false]))=0
    rw [word_append,word_append,op_AAANA A N rel long hTwo,zero_mul,mul_zero]
  | [true,true,true,false,false,true] => exact op_AAANNA A N rel long hTwo
  | [true,true,true,false,false,false] => simp at hc
  | [true,true,false,true,true,true] =>
    show word A N ([]++([true,true,false,true,true]++[true]))=0
    rw [word_append,word_append,op_AANAA A N rel long hTwo,zero_mul,mul_zero]
  | [true,true,false,true,true,false] =>
    show word A N ([]++([true,true,false,true,true]++[false]))=0
    rw [word_append,word_append,op_AANAA A N rel long hTwo,zero_mul,mul_zero]
  | [true,true,false,true,false,true] => exact op_AANANA A N rel long hTwo
  | [true,true,false,true,false,false] => simp at hc
  | [true,true,false,false,true,true] => exact op_AANNAA A N rel long hTwo
  | [true,true,false,false,true,false] => simp at hc
  | [true,true,false,false,false,true] => simp at hc
  | [true,true,false,false,false,false] => simp at hc
  | [true,false,true,true,true,true] =>
    show word A N ([true,false]++([true,true,true,true]++[]))=0
    rw [word_append,word_append,op_AAAA A N rel long hTwo,zero_mul,mul_zero]
  | [true,false,true,true,true,false] =>
    show word A N ([]++([true,false,true,true,true]++[false]))=0
    rw [word_append,word_append,op_ANAAA A N rel long hTwo,zero_mul,mul_zero]
  | [true,false,true,true,false,true] => exact op_ANAANA A N rel long hTwo
  | [true,false,true,true,false,false] => simp at hc
  | [true,false,true,false,true,true] => exact op_ANANAA A N rel long hTwo
  | [true,false,true,false,true,false] => simp at hc
  | [true,false,true,false,false,true] => simp at hc
  | [true,false,true,false,false,false] => simp at hc
  | [true,false,false,true,true,true] => exact op_ANNAAA A N rel long hTwo
  | [true,false,false,true,true,false] => simp at hc
  | [true,false,false,true,false,true] => simp at hc
  | [true,false,false,true,false,false] => simp at hc
  | [true,false,false,false,true,true] => simp at hc
  | [true,false,false,false,true,false] => simp at hc
  | [true,false,false,false,false,true] => simp at hc
  | [true,false,false,false,false,false] => simp at hc
  | [false,true,true,true,true,true] =>
    show word A N ([false]++([true,true,true,true]++[true]))=0
    rw [word_append,word_append,op_AAAA A N rel long hTwo,zero_mul,mul_zero]
  | [false,true,true,true,true,false] =>
    show word A N ([false]++([true,true,true,true]++[false]))=0
    rw [word_append,word_append,op_AAAA A N rel long hTwo,zero_mul,mul_zero]
  | [false,true,true,true,false,true] =>
    show word A N ([false]++([true,true,true,false,true]++[]))=0
    rw [word_append,word_append,op_AAANA A N rel long hTwo,zero_mul,mul_zero]
  | [false,true,true,true,false,false] => simp at hc
  | [false,true,true,false,true,true] =>
    show word A N ([false]++([true,true,false,true,true]++[]))=0
    rw [word_append,word_append,op_AANAA A N rel long hTwo,zero_mul,mul_zero]
  | [false,true,true,false,true,false] => simp at hc
  | [false,true,true,false,false,true] => simp at hc
  | [false,true,true,false,false,false] => simp at hc
  | [false,true,false,true,true,true] =>
    show word A N ([false]++([true,false,true,true,true]++[]))=0
    rw [word_append,word_append,op_ANAAA A N rel long hTwo,zero_mul,mul_zero]
  | [false,true,false,true,true,false] => simp at hc
  | [false,true,false,true,false,true] => simp at hc
  | [false,true,false,true,false,false] => simp at hc
  | [false,true,false,false,true,true] => simp at hc
  | [false,true,false,false,true,false] => simp at hc
  | [false,true,false,false,false,true] => simp at hc
  | [false,true,false,false,false,false] => simp at hc
  | [false,false,true,true,true,true] =>
    show word A N ([false,false]++([true,true,true,true]++[]))=0
    rw [word_append,word_append,op_AAAA A N rel long hTwo,zero_mul,mul_zero]
  | [false,false,true,true,true,false] => simp at hc
  | [false,false,true,true,false,true] => simp at hc
  | [false,false,true,true,false,false] => simp at hc
  | [false,false,true,false,true,true] => simp at hc
  | [false,false,true,false,true,false] => simp at hc
  | [false,false,true,false,false,true] => simp at hc
  | [false,false,true,false,false,false] => simp at hc
  | [false,false,false,true,true,true] => simp at hc
  | [false,false,false,true,true,false] => simp at hc
  | [false,false,false,true,false,true] => simp at hc
  | [false,false,false,true,false,false] => simp at hc
  | [false,false,false,false,true,true] => simp at hc
  | [false,false,false,false,true,false] => simp at hc
  | [false,false,false,false,false,true] => simp at hc
  | [false,false,false,false,false,false] => simp at hc
  | a::b::c::d::e::f::g::t => exact long _ (by simp)

theorem source_all (A N:E)(rel:Relations A N 0 0)
    (long:∀l:List Bool,7≤l.length→word A N l=0) (v w:W)(hy:∀i:Fin 6,seedRows A N 0 0 v w i=0)
    (hTwo:(2:K)≠0)(l:List Bool)(hc:3≤l.count true):word A N l w=0 := by
  match l with
  | [] => simp at hc
  | [true] => simp at hc
  | [false] => simp at hc
  | [true,true] => simp at hc
  | [true,false] => simp at hc
  | [false,true] => simp at hc
  | [false,false] => simp at hc
  | [true,true,true] => exact source_AAA A N rel long v w hy hTwo
  | [true,true,false] => simp at hc
  | [true,false,true] => simp at hc
  | [true,false,false] => simp at hc
  | [false,true,true] => simp at hc
  | [false,true,false] => simp at hc
  | [false,false,true] => simp at hc
  | [false,false,false] => simp at hc
  | [true,true,true,true] =>
    show word A N ([true]++[true,true,true]) w=0
    rw [word_append]
    change word A N [true] (word A N [true,true,true] w)=0
    rw [source_AAA A N rel long v w hy hTwo,map_zero]
  | [true,true,true,false] => exact source_AAAN A N rel long v w hy hTwo
  | [true,true,false,true] => exact source_AANA A N rel long v w hy hTwo
  | [true,true,false,false] => simp at hc
  | [true,false,true,true] => exact source_ANAA A N rel long v w hy hTwo
  | [true,false,true,false] => simp at hc
  | [true,false,false,true] => simp at hc
  | [true,false,false,false] => simp at hc
  | [false,true,true,true] =>
    show word A N ([false]++[true,true,true]) w=0
    rw [word_append]
    change word A N [false] (word A N [true,true,true] w)=0
    rw [source_AAA A N rel long v w hy hTwo,map_zero]
  | [false,true,true,false] => simp at hc
  | [false,true,false,true] => simp at hc
  | [false,true,false,false] => simp at hc
  | [false,false,true,true] => simp at hc
  | [false,false,true,false] => simp at hc
  | [false,false,false,true] => simp at hc
  | [false,false,false,false] => simp at hc
  | [true,true,true,true,true] =>
    show word A N ([true,true]++[true,true,true]) w=0
    rw [word_append]
    change word A N [true,true] (word A N [true,true,true] w)=0
    rw [source_AAA A N rel long v w hy hTwo,map_zero]
  | [true,true,true,true,false] =>
    show word A N ([true]++[true,true,true,false]) w=0
    rw [word_append]
    change word A N [true] (word A N [true,true,true,false] w)=0
    rw [source_AAAN A N rel long v w hy hTwo,map_zero]
  | [true,true,true,false,true] =>
    show word A N ([true]++[true,true,false,true]) w=0
    rw [word_append]
    change word A N [true] (word A N [true,true,false,true] w)=0
    rw [source_AANA A N rel long v w hy hTwo,map_zero]
  | [true,true,true,false,false] => exact source_AAANN A N rel long v w hy hTwo
  | [true,true,false,true,true] =>
    show word A N ([true]++[true,false,true,true]) w=0
    rw [word_append]
    change word A N [true] (word A N [true,false,true,true] w)=0
    rw [source_ANAA A N rel long v w hy hTwo,map_zero]
  | [true,true,false,true,false] => exact source_AANAN A N rel long v w hy hTwo
  | [true,true,false,false,true] => exact source_AANNA A N rel long v w hy hTwo
  | [true,true,false,false,false] => simp at hc
  | [true,false,true,true,true] =>
    show word A N ([true,false]++[true,true,true]) w=0
    rw [word_append]
    change word A N [true,false] (word A N [true,true,true] w)=0
    rw [source_AAA A N rel long v w hy hTwo,map_zero]
  | [true,false,true,true,false] => exact source_ANAAN A N rel long v w hy hTwo
  | [true,false,true,false,true] => exact source_ANANA A N rel long v w hy hTwo
  | [true,false,true,false,false] => simp at hc
  | [true,false,false,true,true] => exact source_ANNAA A N rel long v w hy hTwo
  | [true,false,false,true,false] => simp at hc
  | [true,false,false,false,true] => simp at hc
  | [true,false,false,false,false] => simp at hc
  | [false,true,true,true,true] =>
    show word A N ([false,true]++[true,true,true]) w=0
    rw [word_append]
    change word A N [false,true] (word A N [true,true,true] w)=0
    rw [source_AAA A N rel long v w hy hTwo,map_zero]
  | [false,true,true,true,false] =>
    show word A N ([false]++[true,true,true,false]) w=0
    rw [word_append]
    change word A N [false] (word A N [true,true,true,false] w)=0
    rw [source_AAAN A N rel long v w hy hTwo,map_zero]
  | [false,true,true,false,true] =>
    show word A N ([false]++[true,true,false,true]) w=0
    rw [word_append]
    change word A N [false] (word A N [true,true,false,true] w)=0
    rw [source_AANA A N rel long v w hy hTwo,map_zero]
  | [false,true,true,false,false] => simp at hc
  | [false,true,false,true,true] =>
    show word A N ([false]++[true,false,true,true]) w=0
    rw [word_append]
    change word A N [false] (word A N [true,false,true,true] w)=0
    rw [source_ANAA A N rel long v w hy hTwo,map_zero]
  | [false,true,false,true,false] => simp at hc
  | [false,true,false,false,true] => simp at hc
  | [false,true,false,false,false] => simp at hc
  | [false,false,true,true,true] =>
    show word A N ([false,false]++[true,true,true]) w=0
    rw [word_append]
    change word A N [false,false] (word A N [true,true,true] w)=0
    rw [source_AAA A N rel long v w hy hTwo,map_zero]
  | [false,false,true,true,false] => simp at hc
  | [false,false,true,false,true] => simp at hc
  | [false,false,true,false,false] => simp at hc
  | [false,false,false,true,true] => simp at hc
  | [false,false,false,true,false] => simp at hc
  | [false,false,false,false,true] => simp at hc
  | [false,false,false,false,false] => simp at hc
  | [true,true,true,true,true,true] =>
    show word A N ([true,true,true]++[true,true,true]) w=0
    rw [word_append]
    change word A N [true,true,true] (word A N [true,true,true] w)=0
    rw [source_AAA A N rel long v w hy hTwo,map_zero]
  | [true,true,true,true,true,false] =>
    show word A N ([true,true]++[true,true,true,false]) w=0
    rw [word_append]
    change word A N [true,true] (word A N [true,true,true,false] w)=0
    rw [source_AAAN A N rel long v w hy hTwo,map_zero]
  | [true,true,true,true,false,true] =>
    show word A N ([true,true]++[true,true,false,true]) w=0
    rw [word_append]
    change word A N [true,true] (word A N [true,true,false,true] w)=0
    rw [source_AANA A N rel long v w hy hTwo,map_zero]
  | [true,true,true,true,false,false] =>
    show word A N ([true]++[true,true,true,false,false]) w=0
    rw [word_append]
    change word A N [true] (word A N [true,true,true,false,false] w)=0
    rw [source_AAANN A N rel long v w hy hTwo,map_zero]
  | [true,true,true,false,true,true] =>
    show word A N ([true,true]++[true,false,true,true]) w=0
    rw [word_append]
    change word A N [true,true] (word A N [true,false,true,true] w)=0
    rw [source_ANAA A N rel long v w hy hTwo,map_zero]
  | [true,true,true,false,true,false] =>
    show word A N ([true]++[true,true,false,true,false]) w=0
    rw [word_append]
    change word A N [true] (word A N [true,true,false,true,false] w)=0
    rw [source_AANAN A N rel long v w hy hTwo,map_zero]
  | [true,true,true,false,false,true] =>
    show word A N ([true]++[true,true,false,false,true]) w=0
    rw [word_append]
    change word A N [true] (word A N [true,true,false,false,true] w)=0
    rw [source_AANNA A N rel long v w hy hTwo,map_zero]
  | [true,true,true,false,false,false] => exact source_AAANNN A N rel long v w hy hTwo
  | [true,true,false,true,true,true] =>
    show word A N ([true,true,false]++[true,true,true]) w=0
    rw [word_append]
    change word A N [true,true,false] (word A N [true,true,true] w)=0
    rw [source_AAA A N rel long v w hy hTwo,map_zero]
  | [true,true,false,true,true,false] =>
    show word A N ([true]++[true,false,true,true,false]) w=0
    rw [word_append]
    change word A N [true] (word A N [true,false,true,true,false] w)=0
    rw [source_ANAAN A N rel long v w hy hTwo,map_zero]
  | [true,true,false,true,false,true] =>
    show word A N ([true]++[true,false,true,false,true]) w=0
    rw [word_append]
    change word A N [true] (word A N [true,false,true,false,true] w)=0
    rw [source_ANANA A N rel long v w hy hTwo,map_zero]
  | [true,true,false,true,false,false] => exact source_AANANN A N rel long v w hy hTwo
  | [true,true,false,false,true,true] =>
    show word A N ([true]++[true,false,false,true,true]) w=0
    rw [word_append]
    change word A N [true] (word A N [true,false,false,true,true] w)=0
    rw [source_ANNAA A N rel long v w hy hTwo,map_zero]
  | [true,true,false,false,true,false] => exact source_AANNAN A N rel long v w hy hTwo
  | [true,true,false,false,false,true] => exact source_AANNNA A N rel long v w hy hTwo
  | [true,true,false,false,false,false] => simp at hc
  | [true,false,true,true,true,true] =>
    show word A N ([true,false,true]++[true,true,true]) w=0
    rw [word_append]
    change word A N [true,false,true] (word A N [true,true,true] w)=0
    rw [source_AAA A N rel long v w hy hTwo,map_zero]
  | [true,false,true,true,true,false] =>
    show word A N ([true,false]++[true,true,true,false]) w=0
    rw [word_append]
    change word A N [true,false] (word A N [true,true,true,false] w)=0
    rw [source_AAAN A N rel long v w hy hTwo,map_zero]
  | [true,false,true,true,false,true] =>
    show word A N ([true,false]++[true,true,false,true]) w=0
    rw [word_append]
    change word A N [true,false] (word A N [true,true,false,true] w)=0
    rw [source_AANA A N rel long v w hy hTwo,map_zero]
  | [true,false,true,true,false,false] => exact source_ANAANN A N rel long v w hy hTwo
  | [true,false,true,false,true,true] =>
    show word A N ([true,false]++[true,false,true,true]) w=0
    rw [word_append]
    change word A N [true,false] (word A N [true,false,true,true] w)=0
    rw [source_ANAA A N rel long v w hy hTwo,map_zero]
  | [true,false,true,false,true,false] => exact source_ANANAN A N rel long v w hy hTwo
  | [true,false,true,false,false,true] => exact source_ANANNA A N rel long v w hy hTwo
  | [true,false,true,false,false,false] => simp at hc
  | [true,false,false,true,true,true] =>
    show word A N ([true,false,false]++[true,true,true]) w=0
    rw [word_append]
    change word A N [true,false,false] (word A N [true,true,true] w)=0
    rw [source_AAA A N rel long v w hy hTwo,map_zero]
  | [true,false,false,true,true,false] => exact source_ANNAAN A N rel long v w hy hTwo
  | [true,false,false,true,false,true] => exact source_ANNANA A N rel long v w hy hTwo
  | [true,false,false,true,false,false] => simp at hc
  | [true,false,false,false,true,true] => exact source_ANNNAA A N rel long v w hy hTwo
  | [true,false,false,false,true,false] => simp at hc
  | [true,false,false,false,false,true] => simp at hc
  | [true,false,false,false,false,false] => simp at hc
  | [false,true,true,true,true,true] =>
    show word A N ([false,true,true]++[true,true,true]) w=0
    rw [word_append]
    change word A N [false,true,true] (word A N [true,true,true] w)=0
    rw [source_AAA A N rel long v w hy hTwo,map_zero]
  | [false,true,true,true,true,false] =>
    show word A N ([false,true]++[true,true,true,false]) w=0
    rw [word_append]
    change word A N [false,true] (word A N [true,true,true,false] w)=0
    rw [source_AAAN A N rel long v w hy hTwo,map_zero]
  | [false,true,true,true,false,true] =>
    show word A N ([false,true]++[true,true,false,true]) w=0
    rw [word_append]
    change word A N [false,true] (word A N [true,true,false,true] w)=0
    rw [source_AANA A N rel long v w hy hTwo,map_zero]
  | [false,true,true,true,false,false] =>
    show word A N ([false]++[true,true,true,false,false]) w=0
    rw [word_append]
    change word A N [false] (word A N [true,true,true,false,false] w)=0
    rw [source_AAANN A N rel long v w hy hTwo,map_zero]
  | [false,true,true,false,true,true] =>
    show word A N ([false,true]++[true,false,true,true]) w=0
    rw [word_append]
    change word A N [false,true] (word A N [true,false,true,true] w)=0
    rw [source_ANAA A N rel long v w hy hTwo,map_zero]
  | [false,true,true,false,true,false] =>
    show word A N ([false]++[true,true,false,true,false]) w=0
    rw [word_append]
    change word A N [false] (word A N [true,true,false,true,false] w)=0
    rw [source_AANAN A N rel long v w hy hTwo,map_zero]
  | [false,true,true,false,false,true] =>
    show word A N ([false]++[true,true,false,false,true]) w=0
    rw [word_append]
    change word A N [false] (word A N [true,true,false,false,true] w)=0
    rw [source_AANNA A N rel long v w hy hTwo,map_zero]
  | [false,true,true,false,false,false] => simp at hc
  | [false,true,false,true,true,true] =>
    show word A N ([false,true,false]++[true,true,true]) w=0
    rw [word_append]
    change word A N [false,true,false] (word A N [true,true,true] w)=0
    rw [source_AAA A N rel long v w hy hTwo,map_zero]
  | [false,true,false,true,true,false] =>
    show word A N ([false]++[true,false,true,true,false]) w=0
    rw [word_append]
    change word A N [false] (word A N [true,false,true,true,false] w)=0
    rw [source_ANAAN A N rel long v w hy hTwo,map_zero]
  | [false,true,false,true,false,true] =>
    show word A N ([false]++[true,false,true,false,true]) w=0
    rw [word_append]
    change word A N [false] (word A N [true,false,true,false,true] w)=0
    rw [source_ANANA A N rel long v w hy hTwo,map_zero]
  | [false,true,false,true,false,false] => simp at hc
  | [false,true,false,false,true,true] =>
    show word A N ([false]++[true,false,false,true,true]) w=0
    rw [word_append]
    change word A N [false] (word A N [true,false,false,true,true] w)=0
    rw [source_ANNAA A N rel long v w hy hTwo,map_zero]
  | [false,true,false,false,true,false] => simp at hc
  | [false,true,false,false,false,true] => simp at hc
  | [false,true,false,false,false,false] => simp at hc
  | [false,false,true,true,true,true] =>
    show word A N ([false,false,true]++[true,true,true]) w=0
    rw [word_append]
    change word A N [false,false,true] (word A N [true,true,true] w)=0
    rw [source_AAA A N rel long v w hy hTwo,map_zero]
  | [false,false,true,true,true,false] =>
    show word A N ([false,false]++[true,true,true,false]) w=0
    rw [word_append]
    change word A N [false,false] (word A N [true,true,true,false] w)=0
    rw [source_AAAN A N rel long v w hy hTwo,map_zero]
  | [false,false,true,true,false,true] =>
    show word A N ([false,false]++[true,true,false,true]) w=0
    rw [word_append]
    change word A N [false,false] (word A N [true,true,false,true] w)=0
    rw [source_AANA A N rel long v w hy hTwo,map_zero]
  | [false,false,true,true,false,false] => simp at hc
  | [false,false,true,false,true,true] =>
    show word A N ([false,false]++[true,false,true,true]) w=0
    rw [word_append]
    change word A N [false,false] (word A N [true,false,true,true] w)=0
    rw [source_ANAA A N rel long v w hy hTwo,map_zero]
  | [false,false,true,false,true,false] => simp at hc
  | [false,false,true,false,false,true] => simp at hc
  | [false,false,true,false,false,false] => simp at hc
  | [false,false,false,true,true,true] =>
    show word A N ([false,false,false]++[true,true,true]) w=0
    rw [word_append]
    change word A N [false,false,false] (word A N [true,true,true] w)=0
    rw [source_AAA A N rel long v w hy hTwo,map_zero]
  | [false,false,false,true,true,false] => simp at hc
  | [false,false,false,true,false,true] => simp at hc
  | [false,false,false,true,false,false] => simp at hc
  | [false,false,false,false,true,true] => simp at hc
  | [false,false,false,false,true,false] => simp at hc
  | [false,false,false,false,false,true] => simp at hc
  | [false,false,false,false,false,false] => simp at hc
  | a::b::c::d::e::f::g::t => rw [long _ (by simp),LinearMap.zero_apply]

#print axioms operator_all
#print axioms source_all
end RankFiveQ1RepeatSZeroCoverage
