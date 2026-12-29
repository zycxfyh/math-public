import HLHalfCore

namespace HLHalf

theorem ab_pos {d:Int}(h:d≠0):0<ab d:=by
  unfold ab
  omega

theorem sg_neg {d:Int}(h:d≠0):sg (-d)=!(sg d):=by
  by_cases hp:0<d
  · have hn:¬0< -d:=by omega
    simp [sg,hp,hn] <;> omega
  · have hn:0< -d:=by omega
    simp [sg,hp,hn] <;> omega

theorem flip_valid {x:Col}(h:valid x):valid (flip x):=by
  rcases x with ⟨s,d⟩
  simp [valid,parity,flip] at *
  omega

theorem encStep_validCode(q:State)(x:Col):validCode (encStep q x).2:=by
  rcases x with ⟨s,d⟩
  by_cases h:d=0
  · simp [encStep,validCode,h]
  · have ha:=ab_pos h
    cases q <;> simp [encStep,validCode,h,minusFlag] <;> (try split_ifs) <;> omega

theorem decStep_valid(initial:Bool)(q:State)(x:Coded)
    (h:validCode x):valid (decStep initial q x).2:=by
  rcases x with ⟨s,e⟩
  have he:0≤e:=h
  have hr:=parity_range s
  have hb:=bit_range s e
  have hl:=decoded_later_parity s e
  cases q with
  | none =>
    cases initial <;>
      simp [decStep,valid,parity,signed] at * <;> split_ifs <;> simp_all [signed] <;> omega
  | some old =>
    cases old <;>
      simp [decStep,valid,parity,signed] at * <;> split_ifs <;> simp_all [signed] <;> omega

-- Verify two actual state/output components, not merely a numerical column.
theorem step_right(initial:Bool)(q:State)(x:Coded)(hx:validCode x):
    encStep q (decStep initial q x).2=((decStep initial q x).1,x):=by
  rcases x with ⟨s,e⟩
  have he:0≤e:=hx
  have hr:=parity_range s
  cases q with
  | none =>
    let a:=2*e+parity s
    have ha:0≤a:=by dsimp [a]; omega
    by_cases hz:a=0
    · have hzero:e=0:=by dsimp [a] at hz; omega
      have hz':2*e+parity s=0:=hz
      simp only [decStep,hz',if_true,Prod.fst,Prod.snd]
      simp [encStep,hzero]
    · have hp:0<a:=by omega
      have hsign:=sign_signed initial a hp
      have hab:=ab_signed initial a ha
      have hnon:signed initial a≠0:=by intro hh; rw [hh] at hab; simp [ab] at hab; omega
      have hd: a/2=e:=decode_first_floor s e he
      simp [decStep,encStep,a,hz,hnon,hsign,hab,hd]
  | some old =>
    let f:=bit s e
    let a:=e+f
    have hf:f=0 ∨ f=1:=bit_range s e
    have ha:0≤a:=by rcases hf with h|h <;> dsimp [a] <;> omega
    by_cases hz:a=0
    · have hzero:e=0:=by dsimp [a] at hz; rcases hf with h|h <;> omega
      have hz':e+bit s e=0:=hz
      simp only [decStep,hz',if_true,Prod.fst,Prod.snd]
      simp [encStep,hzero]
    · have hp:0<a:=by omega
      let b:=if f=1 then !old else old
      have hsign:=sign_signed b a hp
      have hab:=ab_signed b a ha
      have hnon:signed b a≠0:=by intro hh; rw [hh] at hab; simp [ab] at hab; omega
      have hflag:minusFlag old (signed b a)=f:=by
        rw [minusFlag,hsign]
        rcases hf with h|h <;> cases old <;> simp [b,h]
      have hrw:a-f=e:=by dsimp [a]; omega
      simp [decStep,encStep,a,f,b,hz,hnon,hsign,hab,hflag,hrw]

theorem step_left(initial:Bool)(q:State)(x:Col)(hx:valid x)
    (hinit:q=none→x.2≠0→initial=sg x.2):
    decStep initial q (encStep q x).2=((encStep q x).1,x):=by
  rcases x with ⟨s,d⟩
  change parity s=parity d at hx
  by_cases hd:d=0
  · subst d
    have hs:s%2=0:=by simpa [parity] using hx
    cases q <;> simp [encStep,decStep,hs,bit,parity]
  · have ha:=ab_pos hd
    have hnon:ab d≠0:=by omega
    have hmag:=signed_mag d
    cases q with
    | none =>
      have hi:initial=sg d:=hinit rfl hd
      have hrec:=first_mag s d hx
      simp [encStep,decStep,hd,hi,hrec,hnon,hmag]
    | some old =>
      let f:=minusFlag old d
      have hf:f=0 ∨ f=1:=by unfold f minusFlag; split_ifs <;> simp
      have hb:bit s (ab d-f)=f:=later_bit s d f hx hf
      have hrec:ab d-f+f=ab d:=by omega
      have hs:(if f=1 then !old else old)=sg d:=by
        cases old <;> cases hsg:sg d <;> simp [f,minusFlag,hsg]
      simp [encStep,decStep,hd,f,hb,hrec,hs,hnon,hmag]

theorem step_enc_flip(q:State)(x:Col):
    encStep (flipState q) (flip x)=
      (flipState (encStep q x).1,(encStep q x).2):=by
  rcases x with ⟨s,d⟩
  by_cases hz:d=0
  · simp [encStep,flip,flipState,hz]
  · have hn:-d≠0:=by omega
    have hs:=sg_neg hz
    cases q with
    | none=>simp [encStep,flip,flipState,hz,hn,ab_neg,hs]
    | some old=>
      cases old <;> cases hsg:sg d <;>
        simp [encStep,flip,flipState,hz,hn,ab_neg,hs,hsg,minusFlag]

theorem step_dec_flip(initial:Bool)(q:State)(x:Coded):
    decStep (!initial) (flipState q) x=
      (flipState (decStep initial q x).1,flip (decStep initial q x).2):=by
  rcases x with ⟨s,e⟩
  cases q with
  | none=>cases initial <;> simp [decStep,flip,flipState,signed] <;> split_ifs <;> simp
  | some old=>cases old <;> simp [decStep,flip,flipState,signed] <;> split_ifs <;> simp

theorem run_enc_valid(q:State)(xs:List Col):allCode (run encStep q xs):=by
  induction xs generalizing q with
  | nil=>simp [run,allCode]
  | cons x xs ih=>
    intro y hy
    simp only [run,List.mem_cons] at hy
    rcases hy with rfl|hy
    · exact encStep_validCode q x
    · exact ih _ y hy

theorem run_dec_valid(initial:Bool)(q:State)(xs:List Coded)(h:allCode xs):
    allValid (run (decStep initial) q xs):=by
  induction xs generalizing q with
  | nil=>simp [run,allValid]
  | cons x xs ih=>
    have hx:=h x (by simp)
    have ht:allCode xs:=fun y hy=>h y (by simp [hy])
    intro y hy
    simp only [run,List.mem_cons] at hy
    rcases hy with rfl|hy
    · exact decStep_valid initial q x hx
    · exact ih _ ht y hy

theorem run_right(initial:Bool)(q:State)(xs:List Coded)(h:allCode xs):
    run encStep q (run (decStep initial) q xs)=xs:=by
  induction xs generalizing q with
  | nil=>rfl
  | cons x xs ih=>
    have hx:=h x (by simp)
    have ht:allCode xs:=fun y hy=>h y (by simp [hy])
    simp only [run]
    rw [step_right initial q x hx]
    simp only [Prod.fst,Prod.snd]
    rw [ih _ ht]

theorem run_left(initial:Bool)(q:State)(xs:List Col)(h:allValid xs)
    (hi:q=none→initial=firstSign xs):
    run (decStep initial) q (run encStep q xs)=xs:=by
  induction xs generalizing q with
  | nil=>rfl
  | cons x xs ih=>
    have hx:=h x (by simp)
    have ht:allValid xs:=fun y hy=>h y (by simp [hy])
    have hs:q=none→x.2≠0→initial=sg x.2:=by
      intro hq hd
      simpa [firstSign,hd] using hi hq
    have hnext:(encStep q x).1=none→initial=firstSign xs:=by
      intro hh
      by_cases hz:x.2=0
      · have hq:q=none:=by simpa [encStep,hz] using hh
        simpa [firstSign,hz] using hi hq
      · simp [encStep,hz] at hh
    simp only [run]
    rw [step_left initial q x hx hs]
    simp only [Prod.fst,Prod.snd]
    rw [ih _ ht hnext]

theorem enc_flip(q:State)(xs:List Col):
    run encStep (flipState q) (xs.map flip)=run encStep q xs:=by
  induction xs generalizing q with
  | nil=>rfl
  | cons x xs ih=>simp [run,step_enc_flip,ih]

theorem dec_flip(initial:Bool)(q:State)(xs:List Coded):
    run (decStep (!initial)) (flipState q) xs=
      (run (decStep initial) q xs).map flip:=by
  induction xs generalizing q with
  | nil=>rfl
  | cons x xs ih=>simp [run,step_dec_flip,ih]

theorem decode_encode_orbit(xs:List Col)(h:allValid xs):
    orbit (decode (encode xs)) xs:=by
  have hh:=run_left (firstSign xs) none xs h (fun _=>rfl)
  cases hf:firstSign xs
  · have hflip:=dec_flip false none (encode xs)
    right
    have hbase:run (decStep false) none (encode xs)=xs:=by simpa [hf,encode] using hh
    simpa [decode,flipState,hbase] using hflip
  · left
    simpa [hf,encode,decode] using hh

theorem encode_decode(xs:List Coded)(h:allCode xs):
    encode (decode xs)=xs:=run_right true none xs h

theorem encode_eq_iff_orbit(xs ys:List Col)(hx:allValid xs)(hy:allValid ys):
    encode xs=encode ys ↔ orbit xs ys:=by
  constructor
  · intro h
    have hdx:=decode_encode_orbit xs hx
    have hdy:=decode_encode_orbit ys hy
    rw [h] at hdx
    unfold orbit at *
    have invol (zs:List Col):(zs.map flip).map flip=zs:=by
      induction zs with
      | nil=>rfl
      | cons z zs ih=>simp [flip,ih]
    rcases hdx with a|a <;> rcases hdy with b|b
    · left; exact a.symm.trans b
    · right; exact a.symm.trans b
    · right
      have hh:=congrArg (List.map flip) (a.symm.trans b)
      simpa [invol] using hh
    · left
      have hh:=congrArg (List.map flip) (a.symm.trans b)
      simpa [invol] using hh
  · intro h
    rcases h with h|h
    · exact congrArg encode h
    · rw [h]
      simpa [encode,flipState] using enc_flip none ys

end HLHalf
