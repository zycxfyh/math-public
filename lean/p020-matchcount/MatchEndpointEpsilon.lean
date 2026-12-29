import MatchEndpointGap
namespace MatchingCount.SelectionLift
open FullPair

def ceilGroups (n b:Nat) : Nat := (n+b-1)/b

theorem ceilGroups_spec (n b:Nat) (hn:0<n) (hb:0<b) :
    let g:=ceilGroups n b
    0<g ∧ (g-1)*b<n ∧ n≤g*b ∧ g*b≤n+b-1 := by
  let g:=ceilGroups n b
  have hu:g*b≤n+b-1:=Nat.div_mul_le_self _ _
  have hm:=Nat.mod_lt (n+b-1) hb
  have he:=Nat.mod_add_div (n+b-1) b
  rw [Nat.mul_comm b ((n+b-1)/b)] at he
  change (n+b-1)%b+g*b=n+b-1 at he
  have hc:n≤g*b:=by omega
  have hg:0<g:=by
    by_contra hnot
    have h0:g=0:=by omega
    rw [h0,zero_mul] at hc
    omega
  have hh:(g-1)*b+b=g*b:=by
    calc
      (g-1)*b+b=(g-1+1)*b:=by rw [Nat.add_mul,one_mul]
      _=g*b:=by rw [Nat.sub_add_cancel (show 1≤g by omega)]
  change 0<g ∧ (g-1)*b<n ∧ n≤g*b ∧ g*b≤n+b-1
  exact ⟨hg,by omega,hc,hu⟩

theorem epsilon_budget {n M j:Nat} (hM:0<M) (hj:0<j)
    (hsmall:160000*M*M*j≤n) :
    let b:=400*M
    let g:=ceilGroups n b
    j≤g ∧ 0<b ∧ (g-1)*b<n ∧ n≤g*b ∧
      M*(99*g+100*(j*b)+2)≤n := by
  let b:=400*M
  let g:=ceilGroups n b
  have hM1:1≤M:=by omega
  have hj1:1≤j:=by omega
  have hMM:M≤M*M:=by
    simpa using Nat.mul_le_mul_left M hM1
  have hMMj:M*M≤M*M*j:=by
    simpa using Nat.mul_le_mul_left (M*M) hj1
  have hMbig:M≤M*M*j:=hMM.trans hMMj
  have hbig:160000*M≤n:=by
    have hh:=Nat.mul_le_mul_left 160000 hMbig
    rw [←Nat.mul_assoc,←Nat.mul_assoc] at hh
    exact hh.trans hsmall
  have hn:0<n:=by omega
  have hb:0<b:=by dsimp [b];omega
  have H:=ceilGroups_spec n b hn hb
  change 0<g ∧ (g-1)*b<n ∧ n≤g*b ∧ g*b≤n+b-1 at H
  have hMb:j*b≤n:=by
    have hh:=Nat.mul_le_mul_right j hMM
    have hh2:400*(M*j)≤400*(M*M*j):=Nat.mul_le_mul_left 400 hh
    have hstep:400*(M*M*j)≤160000*(M*M*j):=Nat.mul_le_mul_right _ (by decide)
    calc
      j*b = 400*(M*j) := by dsimp [b];ring
      _ ≤ 400*(M*M*j) := hh2
      _ ≤ 160000*(M*M*j) := hstep
      _ = 160000*M*M*j := by ring
      _ ≤ n := hsmall
  have hjg:j≤g:=by
    by_contra hn
    have hlt:g*b<j*b:=Nat.mul_lt_mul_of_pos_right (lt_of_not_ge hn) hb
    omega
  have hbnd:400*(M*g)≤n+400*M:=by
    calc
      400*(M*g)=g*b:=by dsimp [b];ring
      _ ≤ n+b-1:=H.2.2.2
      _ ≤ n+400*M:=by dsimp [b];omega
  have h99:=Nat.mul_le_mul_left 99 hbnd
  have h100:=Nat.mul_le_mul_left 100 hsmall
  have htarget:400*(M*(99*g+100*(j*b)+2))=
      99*(400*(M*g))+100*(160000*M*M*j)+800*M:=by dsimp [b];ring
  have hscaled:400*(M*(99*g+100*(j*b)+2))≤400*n:=by
    rw [htarget]
    omega
  change j≤g ∧ 0<b ∧ (g-1)*b<n ∧ n≤g*b ∧ M*(99*g+100*(j*b)+2)≤n
  exact ⟨hjg,hb,H.2.1,H.2.2.1,by omega⟩

/-- Uniform integer modulus: endpoint distance at most n/(160000 M^2)
forces relative worst-announcement saving at most 1/M. No real-valued
limits or appeal to an unproved linear selector. -/
theorem endpoint_epsilon {m M:Nat} (k:Key m) (hk:k.val+1<2*m) (hM:0<M)
    (hsmall:160000*M*M*endpointRank k≤2*m) :
    ∃ r:Nat,(∃ p:Order m,Legal k (some r) p) ∧
      ∀ C A:Nat,PathExact k none C → PathExact k (some r) A →
        A≤C ∧ M*(C-A)≤2*m := by
  let b:=400*M
  let g:=ceilGroups (2*m) b
  have H:=epsilon_budget hM (endpoint_positive k) hsmall
  change endpointRank k≤g ∧ 0<b ∧ (g-1)*b<2*m ∧ 2*m≤g*b ∧
    M*(99*g+100*(endpointRank k*b)+2)≤2*m at H
  obtain ⟨r,hfeas,hgap⟩:=endpoint_gap k hk H.1 H.2.1 H.2.2.1 H.2.2.2.1
  exact ⟨r,hfeas,fun C A hC hA=>⟨(hgap C A hC hA).1,
    (Nat.mul_le_mul_left M (hgap C A hC hA).2).trans H.2.2.2.2⟩⟩

#print axioms ceilGroups_spec
#print axioms epsilon_budget
#print axioms endpoint_epsilon
end MatchingCount.SelectionLift

