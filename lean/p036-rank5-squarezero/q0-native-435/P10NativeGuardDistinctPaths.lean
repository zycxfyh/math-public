import P10NativeGuardRepeatedEps
import Mathlib.Tactic.NoncommRing

/-! UNCOMPILED distinct-root path separation. No spectral theorem or
matrix coordinates: the later exact quadratic projector lemma supplies
these native linear maps R,S,Jr,Js from P(T)^2=0. -/
noncomputable section
namespace P10NativeGuardDistinctPaths
open P10NativeGuardRepeatedEps
variable {K W:Type*}[Field K][AddCommGroup W][Module K W]
local notation "E"=>Module.End K W

theorem output_separate(R S:E)(hSplit:R+S=1)(x y:W)
    (hx:R x=0)(hy:S y=0)(h:x+y=0):x=0∧y=0:=by
  have hS:=congrArg S h
  rw [map_add,map_zero,hy,add_zero] at hS
  have h0:(R+S) x=0:=by simp [LinearMap.add_apply,hx,hS]
  rw [hSplit,Module.End.one_apply] at h0
  exact ⟨h0,by simpa [h0] using h⟩

/-- Pair outputs separate even for a generalized-root input. -/
theorem pairs_separate(A R S:E)(hSplit:R+S=1)
    (hr:R*A*R*A=0)(hs:S*A*S*A=0)(x:W)(hx:(A^2) x=0):
    (A*R*A) x=0∧(A*S*A) x=0:=by
  apply output_separate R S hSplit
  · change (R*(A*R*A)) x=0
    have he:R*(A*R*A)=R*A*R*A:=by noncomm_ring
    rw [he,hr,LinearMap.zero_apply]
  · change (S*(A*S*A)) x=0
    have he:S*(A*S*A)=S*A*S*A:=by noncomm_ring
    rw [he,hs,LinearMap.zero_apply]
  · have he:A*R*A+A*S*A=A^2:=by
      calc
        _=A*(R+S)*A:=by noncomm_ring
        _=A^2:=by rw [hSplit,mul_one,pow_two]
    rw [←LinearMap.add_apply,he,hx]

/-- Exact three-A path vanishing: once same-root consecutive
projections are zero, the two off-diagonal continuations land in
different roots. A³=0 separates them, not a cancelling sum assumption. -/
theorem three_path_products(A R S:E)(hSplit:R+S=1)
    (hr:R*A*R*A=0)(hs:S*A*S*A=0)(hc:A^3=0):
    A*R*A*R*A=0∧A*R*A*S*A=0∧A*S*A*R*A=0∧A*S*A*S*A=0:=by
  have hrr:A*R*A*R*A=0:=by
    calc
      _=A*(R*A*R*A):=by noncomm_ring
      _=0:=by rw [hr,mul_zero]
  have hss:A*S*A*S*A=0:=by
    calc
      _=A*(S*A*S*A):=by noncomm_ring
      _=0:=by rw [hs,mul_zero]
  have hsum:A*R*A*S*A+A*S*A*R*A=0:=by
    have he:A*(R+S)*A*(R+S)*A=A^3:=by rw [hSplit,mul_one,mul_one,pow_succ,pow_two]
    have hh:A*(R+S)*A*(R+S)*A=
      A*R*A*R*A+A*R*A*S*A+(A*S*A*R*A+A*S*A*S*A):=by noncomm_ring
    rw [hh,hrr,hss,zero_add,add_zero,hc] at he
    exact he
  have hrs:R*(A*R*A*S*A)=0:=by
    calc
      _=(R*A*R*A)*S*A:=by noncomm_ring
      _=0:=by rw [hr,zero_mul,zero_mul]
  have hsr:S*(A*S*A*R*A)=0:=by
    calc
      _=(S*A*S*A)*R*A:=by noncomm_ring
      _=0:=by rw [hs,zero_mul,zero_mul]
  have hx:∀x:W,(A*R*A*S*A) x=0∧(A*S*A*R*A) x=0:=by
    intro x
    apply output_separate R S hSplit
    · change (R*(A*R*A*S*A)) x=0;rw [hrs,LinearMap.zero_apply]
    · change (S*(A*S*A*R*A)) x=0;rw [hsr,LinearMap.zero_apply]
    · rw [←LinearMap.add_apply,hsum,LinearMap.zero_apply]
  exact ⟨hrr,LinearMap.ext (fun x=>(hx x).1),LinearMap.ext (fun x=>(hx x).2),hss⟩

theorem split_T_powers(A T R S:E)(r s:K)(hSplit:R+S=1)
    (hTR:T*(R*A)=r • (R*A))(hTS:T*(S*A)=s • (S*A)):
    ∀i:Nat,T^i*A=r^i • (R*A)+s^i • (S*A):=by
  intro i
  induction i with
  | zero=>simp [←add_mul,hSplit]
  | succ i ih=>
    rw [pow_succ',mul_assoc,ih,mul_add,mul_smul_comm,mul_smul_comm,hTR,hTS,
      smul_smul,smul_smul,pow_succ,pow_succ]

theorem three_gaps(A T R S:E)(r s:K)(hSplit:R+S=1)
    (hTR:T*(R*A)=r • (R*A))(hTS:T*(S*A)=s • (S*A))
    (hr:R*A*R*A=0)(hs:S*A*S*A=0)(hc:A^3=0):
    ∀i j:Nat,A*T^i*A*T^j*A=0:=by
  obtain ⟨hrr,hrs,hsr,hss⟩:=three_path_products A R S hSplit hr hs hc
  intro i j
  have he:A*T^i*A*T^j*A=A*(T^i*A)*(T^j*A):=by noncomm_ring
  rw [he,split_T_powers A T R S r s hSplit hTR hTS i,
    split_T_powers A T R S r s hSplit hTR hTS j]
  simp only [mul_add,add_mul,mul_smul_comm,smul_mul_assoc]
  have h1:A*(R*A)*(R*A)=0:=by simpa [mul_assoc] using hrr
  have h2:A*(R*A)*(S*A)=0:=by simpa [mul_assoc] using hrs
  have h3:A*(S*A)*(R*A)=0:=by simpa [mul_assoc] using hsr
  have h4:A*(S*A)*(S*A)=0:=by simpa [mul_assoc] using hss
  simp [h1,h2,h3,h4]

/-- Consumer of the exact projected y2 and y3 source equations.
The first equation has been divided by r−s. Each exceptional
a_i=0 has the separately derived A² annihilator on its root space. -/
theorem seed_four_paths(A R S:E)(w:W)(ar as:K)
    (hSplit:R+S=1)(hr:R*A*R*A=0)(hs:S*A*S*A=0)
    (hy2:ar • ((A*R*A*R) w)-as • ((A*S*A*S) w)=0)
    (hy3:ar • ((A^2*R) w)+as • ((A^2*S) w)=0)
    (hExceptionalR:ar=0→(A^2*R) w=0)
    (hExceptionalS:as=0→(A^2*S) w=0):
    (A*R*A*R) w=0∧(A*R*A*S) w=0∧
    (A*S*A*R) w=0∧(A*S*A*S) w=0:=by
  let kr:W:=(A*R*A*R) w
  let ks:W:=(A*S*A*S) w
  let lr:W:=(A*S*A*R) w
  let ls:W:=(A*R*A*S) w
  have hkr:R kr=0:=by
    change (R*(A*R*A*R)) w=0
    rw [show R*(A*R*A*R)=(R*A*R*A)*R by noncomm_ring,hr,zero_mul,LinearMap.zero_apply]
  have hks:S ks=0:=by
    change (S*(A*S*A*S)) w=0
    rw [show S*(A*S*A*S)=(S*A*S*A)*S by noncomm_ring,hs,zero_mul,LinearMap.zero_apply]
  have hlr:S lr=0:=by
    change (S*(A*S*A*R)) w=0
    rw [show S*(A*S*A*R)=(S*A*S*A)*R by noncomm_ring,hs,zero_mul,LinearMap.zero_apply]
  have hls:R ls=0:=by
    change (R*(A*R*A*S)) w=0
    rw [show R*(A*R*A*S)=(R*A*R*A)*S by noncomm_ring,hr,zero_mul,LinearMap.zero_apply]
  have hh:ar • kr=0∧as • ks=0:=by
    obtain ⟨h1,h2⟩:=output_separate R S hSplit (ar • kr) (-(as • ks))
      (by rw [map_smul,hkr,smul_zero]) (by rw [map_neg,map_smul,hks,smul_zero,neg_zero])
      (by simpa [kr,ks,sub_eq_add_neg] using hy2)
    exact ⟨h1,neg_eq_zero.mp h2⟩
  have hR:A^2*R=A*R*A*R+A*S*A*R:=by
    calc
      _=A*(R+S)*A*R:=by rw [hSplit,mul_one,pow_two]
      _=_:=by noncomm_ring
  have hS:A^2*S=A*S*A*S+A*R*A*S:=by
    calc
      _=A*(R+S)*A*S:=by rw [hSplit,mul_one,pow_two]
      _=_:=by noncomm_ring
  have hll:as • ls=0∧ar • lr=0:=by
    rw [hR,hS,LinearMap.add_apply,LinearMap.add_apply] at hy3
    have hsum:ar • lr+as • ls=0:=by
      change ar • (kr+lr)+as • (ks+ls)=0 at hy3
      simpa [smul_add,hh.1,hh.2] using hy3
    exact output_separate R S hSplit (as • ls) (ar • lr)
      (by rw [map_smul,hls,smul_zero]) (by rw [map_smul,hlr,smul_zero])
      (by simpa [add_comm] using hsum)
  have hpR:kr=0∧lr=0:=by
    by_cases ha:ar=0
    · have h:=hExceptionalR ha
      rw [hR,LinearMap.add_apply] at h
      exact output_separate R S hSplit kr lr hkr hlr h
    · exact ⟨cancel_scalar _ ha _ hh.1,cancel_scalar _ ha _ hll.2⟩
  have hpS:ls=0∧ks=0:=by
    by_cases ha:as=0
    · have h:=hExceptionalS ha
      rw [hS,LinearMap.add_apply] at h
      change ks+ls=0 at h
      exact output_separate R S hSplit ls ks hls hks (by simpa only [add_comm] using h)
    · exact ⟨cancel_scalar _ ha _ hll.1,cancel_scalar _ ha _ hh.2⟩
  exact ⟨hpR.1,hpS.1,hpR.2,hpS.2⟩

/-- A finite two-eigenvalue generalized block recurrence. If L kills
both root components of w and their length-one Jordan parts, every
inserted T power still kills. No diagonalization of T on all of W. -/
theorem root_power_seed(T R S Jr Js L:E)(r s:K)(w:W)
    (hSplit:R+S=1)(hTR:T*R=r • R+Jr)(hTS:T*S=s • S+Js)
    (hTJr:T*Jr=r • Jr)(hTJs:T*Js=s • Js)
    (hR:(L*R) w=0)(hS:(L*S) w=0)
    (hJr:(L*Jr) w=0)(hJs:(L*Js) w=0):
    ∀j:Nat,(L*T^j) w=0:=by
  have hjr:∀j:Nat,T^j*Jr=r^j • Jr:=by
    intro j
    induction j with
    | zero=>simp
    | succ j ih=>rw [pow_succ',mul_assoc,ih,mul_smul_comm,hTJr,smul_smul,pow_succ]
  have hjs:∀j:Nat,T^j*Js=s^j • Js:=by
    intro j
    induction j with
    | zero=>simp
    | succ j ih=>rw [pow_succ',mul_assoc,ih,mul_smul_comm,hTJs,smul_smul,pow_succ]
  have hrp:∀j:Nat,(L*T^j*R) w=0:=by
    intro j
    induction j with
    | zero=>simpa using hR
    | succ j ih=>
      have he:L*T^(j+1)*R=L*(T^j*(T*R)):=by rw [pow_succ,mul_assoc,mul_assoc]
      rw [he,hTR,mul_add,mul_smul_comm,hjr,mul_add,mul_smul_comm,mul_smul_comm,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.smul_apply,←mul_assoc,ih,hJr,smul_zero,smul_zero,add_zero]
  have hsp:∀j:Nat,(L*T^j*S) w=0:=by
    intro j
    induction j with
    | zero=>simpa using hS
    | succ j ih=>
      have he:L*T^(j+1)*S=L*(T^j*(T*S)):=by rw [pow_succ,mul_assoc,mul_assoc]
      rw [he,hTS,mul_add,mul_smul_comm,hjs,mul_add,mul_smul_comm,mul_smul_comm,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.smul_apply,←mul_assoc,ih,hJs,smul_zero,smul_zero,add_zero]
  intro j
  rw [←mul_one (L*T^j),←hSplit,mul_add,LinearMap.add_apply,hrp,hsp,add_zero]

#print axioms pairs_separate
#print axioms three_gaps
#print axioms seed_four_paths
#print axioms root_power_seed
end P10NativeGuardDistinctPaths
