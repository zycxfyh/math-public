import P036F3EpsilonSparseData0
import P036F3EpsilonSparseData1
import P036F3EpsilonSparseData2
import P036F3EpsilonSparseData3
import P036F3EpsilonSparseData4
import P036F3EpsilonSparseData5
import P036F3EpsilonSparseFinalChunk68
import P036F3EpsilonSparseFinalChunk71
/- UNCOMPILED lifting modulo length≥6 to actual nilpotent word algebra.
   The finite certificate is never used as an assumption of truncation. -/
namespace P036F3Epsilon
open P036F3PointwiseCert P036F3EpsilonCert RankFiveQ1DoubleWord P10NativeFormalCancellation
variable {W:Type*}[AddCommGroup W][Module F W]
local notation "Ew"=>Module.End F W

theorem cut_five {A J:Ew}{v w:W}(h:WordRel J A v w) (P:Ew)
    (hv:∀l:List Bool,6≤l.length→P (word A J l v)=0)
    (hw:∀l:List Bool,6≤l.length→P (word A J l w)=0)
    (l:List Bool) (hl:l.length=5):
    P (word A J l v)=0∧P (word A J l w)=0:=by
  rcases l with _|⟨a,l⟩
  · simp at hl
  rcases l with _|⟨b,l⟩
  · simp at hl
  rcases l with _|⟨c,l⟩
  · simp at hl
  rcases l with _|⟨d,l⟩
  · simp at hl
  rcases l with _|⟨e,l⟩
  · simp at hl
  cases l with
  | nil =>
    cases a <;> cases b <;> cases c <;> cases d <;> cases e <;>
      first
      | exact ⟨cut0 h P hv hw,cut1 h P hv hw⟩
      | exact ⟨cut2 h P hv hw,cut3 h P hv hw⟩
      | exact ⟨cut4 h P hv hw,cut5 h P hv hw⟩
      | exact ⟨cut6 h P hv hw,cut7 h P hv hw⟩
      | exact ⟨cut8 h P hv hw,cut9 h P hv hw⟩
      | exact ⟨cut10 h P hv hw,cut11 h P hv hw⟩
      | exact ⟨cut12 h P hv hw,cut13 h P hv hw⟩
      | exact ⟨cut14 h P hv hw,cut15 h P hv hw⟩
      | exact ⟨cut16 h P hv hw,cut17 h P hv hw⟩
      | exact ⟨cut18 h P hv hw,cut19 h P hv hw⟩
      | exact ⟨cut20 h P hv hw,cut21 h P hv hw⟩
      | exact ⟨cut22 h P hv hw,cut23 h P hv hw⟩
      | exact ⟨cut24 h P hv hw,cut25 h P hv hw⟩
      | exact ⟨cut26 h P hv hw,cut27 h P hv hw⟩
      | exact ⟨cut28 h P hv hw,cut29 h P hv hw⟩
      | exact ⟨cut30 h P hv hw,cut31 h P hv hw⟩
      | exact ⟨cut32 h P hv hw,cut33 h P hv hw⟩
      | exact ⟨cut34 h P hv hw,cut35 h P hv hw⟩
      | exact ⟨cut36 h P hv hw,cut37 h P hv hw⟩
      | exact ⟨cut38 h P hv hw,cut39 h P hv hw⟩
      | exact ⟨cut40 h P hv hw,cut41 h P hv hw⟩
      | exact ⟨cut42 h P hv hw,cut43 h P hv hw⟩
      | exact ⟨cut44 h P hv hw,cut45 h P hv hw⟩
      | exact ⟨cut46 h P hv hw,cut47 h P hv hw⟩
      | exact ⟨cut48 h P hv hw,cut49 h P hv hw⟩
      | exact ⟨cut50 h P hv hw,cut51 h P hv hw⟩
      | exact ⟨cut52 h P hv hw,cut53 h P hv hw⟩
      | exact ⟨cut54 h P hv hw,cut55 h P hv hw⟩
      | exact ⟨cut56 h P hv hw,cut57 h P hv hw⟩
      | exact ⟨cut58 h P hv hw,cut59 h P hv hw⟩
      | exact ⟨cut60 h P hv hw,cut61 h P hv hw⟩
      | exact ⟨cut62 h P hv hw,cut63 h P hv hw⟩
  | cons f l=>simp at hl

def SeedKills (A J:Ew) (v w:W) (n:Nat):Prop:=
  ∀l:List Bool,n≤l.length→word A J l v=0∧word A J l w=0

theorem lift_one {A J:Ew}{v w:W}(h:WordRel J A v w) (n:Nat) (hn:5≤n)
    (hnext:SeedKills A J v w (n+1)):SeedKills A J v w n:=by
  intro l hl
  by_cases hlong:n+1≤l.length
  · exact hnext l hlong
  have hlen:l.length=n:=by omega
  let u:=l.take (n-5)
  let t:=l.drop (n-5)
  let P:=word A J u
  have hu:u.length=n-5:=by simp [u,List.length_take,hlen,Nat.sub_le]
  have ht:t.length=5:=by simp [t,List.length_drop,hlen];omega
  have hv (s:List Bool) (hs:6≤s.length):P (word A J s v)=0:=by
    have hh:=(hnext (u++s) (by simp [hu];omega)).1
    simpa [P,word_append,Module.End.mul_apply] using hh
  have hw (s:List Bool) (hs:6≤s.length):P (word A J s w)=0:=by
    have hh:=(hnext (u++s) (by simp [hu];omega)).2
    simpa [P,word_append,Module.End.mul_apply] using hh
  have hh:=cut_five h P hv hw t ht
  simpa only [P,←Module.End.mul_apply,←word_append,u,t,List.take_append_drop] using hh

theorem seed_five {A J:Ew}{v w:W}(h:WordRel J A v w)
    (h12:∀l:List Bool,12≤l.length→word A J l=0):SeedKills A J v w 5:=by
  have h12s:SeedKills A J v w 12:=by
    intro l hl; rw [h12 l hl]; simp
  have h11:=lift_one h 11 (by decide) h12s
  have h10:=lift_one h 10 (by decide) h11
  have h9:=lift_one h 9 (by decide) h10
  have h8:=lift_one h 8 (by decide) h9
  have h7:=lift_one h 7 (by decide) h8
  have h6:=lift_one h 6 (by decide) h7
  exact lift_one h 5 (by decide) h6

theorem all_word_five {A J T:Ew}{v w:W}(hT:T=1+J)
    (hGen:Generated A T (epsSeedV T A v w) (epsSeedW A v w))
    (h5:SeedKills A J v w 5):∀l:List Bool,5≤l.length→word A J l=0:=by
  let L:Submodule F W:=
    {carrier:={x|∀l:List Bool,5≤l.length→word A J l x=0}
     zero_mem':=by intro l hl; exact map_zero _
     add_mem':=by intro x y hx hy l hl; rw [map_add,hx l hl,hy l hl,add_zero]
     smul_mem':=by intro a x hx l hl; rw [map_smul,hx l hl,smul_zero]}
  have hv:v∈L:=fun l hl=>(h5 l hl).1
  have hw:w∈L:=fun l hl=>(h5 l hl).2
  have ha:∀x∈L,A x∈L:=by
    intro x hx l hl
    have hh:=hx (l++[true]) (by simp;omega)
    simpa [word_append,word,letter,Module.End.mul_apply] using hh
  have hj:∀x∈L,J x∈L:=by
    intro x hx l hl
    have hh:=hx (l++[false]) (by simp;omega)
    simpa [word_append,word,letter,Module.End.mul_apply] using hh
  have ht:∀x∈L,T x∈L:=by
    intro x hx
    rw [hT,LinearMap.add_apply,Module.End.one_apply]
    exact L.add_mem hx (hj _ hx)
  have hV:epsSeedV T A v w∈L:=by
    exact L.add_mem (L.add_mem (L.add_mem (L.sub_mem (L.smul_mem _ (ht _ hv)) hv)
      (ht _ hw)) (L.smul_mem _ (ha _ hv))) (ha _ hw)
  have hW:epsSeedW A v w∈L:=by
    exact L.add_mem (L.add_mem hw (ha _ hv)) (L.smul_mem _ (ha _ hw))
  have htop:L=⊤:=hGen L hV hW ha ht
  intro l hl
  apply LinearMap.ext
  intro x
  have hx:x∈L:=by rw [htop]; exact Submodule.mem_top
  exact hx l hl


end P036F3Epsilon
