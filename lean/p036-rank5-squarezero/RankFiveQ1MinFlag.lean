import RankFiveCanonical
import RankFiveQ1RepeatSZeroCoverage
import RankFiveQ1MinWordClosure

noncomputable section
namespace RankFiveQ1MinFlag
open RankFiveFullFlag RankFiveCanonical RankFiveInvariantTransfer RankFiveQ1DoubleWord
variable {K W:Type*} [Field K] [AddCommGroup W] [Module K W]
local notation "E" => Module.End K W

theorem nil_four_lowers (N:E)(S:Submodule K W)(z:W)(hz:z∉S)
    (hs:∀x∈S,N x∈S)(hn:∀x,N (N (N (N x)))=0)
    (h:N z∈S⊔Submodule.span K {z}):N z∈S:=by
  obtain ⟨u,hu,y,hy,he⟩:=Submodule.mem_sup.mp h
  obtain ⟨c,rfl⟩:=Submodule.mem_span_singleton.mp hy
  have hd:N z-c • z∈S:=by rw [←he]; simpa using hu
  have step(k:ℕ):(N^k) z-c^k • z∈S:=by
    induction k with
    |zero=>simp
    |succ k ih=>
      have he':(N^(k+1)) z-c^(k+1) • z=
          N ((N^k) z-c^k • z)+c^k • (N z-c • z):=by
        simp [pow_succ',Module.End.mul_apply,map_sub,map_smul,smul_sub,smul_smul,pow_succ] <;> module
      rw [he'];exact S.add_mem (hs _ ih) (S.smul_mem _ hd)
  by_cases hc:c=0
  · simpa [hc] using hd
  have hh:=step 4
  have he4:(N^4) z=0:=by simpa [pow_succ,Module.End.mul_apply] using hn z
  rw [he4,zero_sub,←neg_smul] at hh
  have hnon:-(c^4)≠0:=neg_ne_zero.mpr (pow_ne_zero _ hc)
  have hm:=S.smul_mem (-(c^4))⁻¹ hh
  rw [smul_smul,inv_mul_cancel₀ hnon,one_smul] at hm
  exact False.elim (hz hm)

theorem flag_length_le [FiniteDimensional K W](n:ℕ)(F:ℕ→Submodule K W)
    (h0:F 0=⊥)(hs:∀i<n,∃w:W,w∉F i∧F (i+1)=F i⊔Submodule.span K {w}):
    n≤Module.finrank K W:=by
  classical
  let b:Fin n→W:=fun i=>Classical.choose (hs i.val i.isLt)
  have hb(i:Fin n):b i∉F i.val∧F (i.val+1)=F i.val⊔Submodule.span K {b i}:=
    Classical.choose_spec (hs i.val i.isLt)
  have eq(i:ℕ)(hi:i≤n):F i=earlier (K:=K) b i:=by
    induction i with
    |zero=>rw [h0,earlier_zero]
    |succ i ih=>
      have hik:i<n:=by omega
      rw [(hb ⟨i,hik⟩).2,ih (Nat.le_of_lt hik),earlier_succ b i hik]
  have hli:LinearIndependent K b:=earlier_independent b (fun i=>by
    rw [←eq i.val (Nat.le_of_lt i.isLt)]
    exact (hb i).1)
  simpa using hli.fintype_card_le_finrank

theorem length_nil [FiniteDimensional K W](A B:E)(b:K)(hf:HasFlag A B)
    (hN:∀x,(B-b • 1) ((B-b • 1) ((B-b • 1) ((B-b • 1) x)))=0)
    (hd:Module.finrank K W≤5):
    ∀l:List Bool,5≤l.length→word A (B-b • 1) l=0:=by
  let N:=B-b • (1:E)
  obtain ⟨n,F,h0,ht,hs,hB,hA⟩:=hf
  have hn:n≤5:=(flag_length_le n F h0 hs).trans hd
  have hstable(i:ℕ)(hi:i≤n)(x:W)(hx:x∈F i):N x∈F i:=by
    change B x-b • x∈F i
    exact (F i).sub_mem (hB i hi x hx) ((F i).smul_mem _ hx)
  have hNlower(i:ℕ)(hi:i<n)(x:W)(hx:x∈F (i+1)):N x∈F i:=by
    obtain ⟨z,hz,he⟩:=hs i hi
    have hzF:z∈F (i+1):=by rw [he]; exact Submodule.mem_sup.mpr ⟨0,Submodule.zero_mem _,z,Submodule.mem_span_singleton_self z,zero_add z⟩
    have hNz:N z∈F i:=by
      apply nil_four_lowers N (F i) z hz (hstable i (by omega)) hN
      rw [←he]; exact hstable (i+1) (by omega) z hzF
    rw [he] at hx
    obtain ⟨u,hu,y,hy,rfl⟩:=Submodule.mem_sup.mp hx
    obtain ⟨c,rfl⟩:=Submodule.mem_span_singleton.mp hy
    rw [map_add,map_smul]; exact (F i).add_mem (hstable i (by omega) u hu) ((F i).smul_mem _ hNz)
  have all(l:List Bool)(i:ℕ)(hi:i≤n)(x:W)(hx:x∈F i):word A N l x∈F (i-l.length):=by
    induction l with
    |nil=>simpa [word] using hx
    |cons t l ih=>
      have hm:=ih
      by_cases hlen : l.length < i
      · have h1:i-l.length=(i-(l.length+1))+1:=by omega
        have h2:i-(l.length+1)<n:=by omega
        rw [h1] at hm
        cases t
        · exact hNlower _ h2 _ hm
        · exact hA _ h2 _ hm
      · have he:i-l.length=0:=by omega
        rw [he,h0,Submodule.mem_bot] at hm
        cases t <;> simp [word,letter,Module.End.mul_apply,hm]
  intro l hl
  ext x
  have hh:=all l n le_rfl x (by rw [ht];exact Submodule.mem_top)
  rw [show n-l.length=0 from by omega,h0,Submodule.mem_bot] at hh
  exact hh

#print axioms nil_four_lowers
#print axioms flag_length_le
#print axioms length_nil
end RankFiveQ1MinFlag