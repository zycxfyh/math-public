import RankFiveQ1MinWordClosure

noncomputable section
namespace RankFiveQ1IdempotentD0
open RankFiveQ1RepeatedFullFacts RankFiveQ1RepeatedScale RankFiveQ1DoubleWord
open RankFiveQ1MinWordClosure RankFiveInvariantTransfer
variable {K W:Type*}[Field K][AddCommGroup W][Module K W]
local notation "E" => Module.End K W

/-- Prefix kills length-three tails. Exact doubled source rows and the
idempotency relation kill each pair on the seed, anticommuting the mixed pair. -/
theorem pair (A N f:E)(v w t:W)
    (hy:∀i:Fin 6,seedRows2 A N 0 (-1) v w i=0)
    (hi:w+(2:K) • v=N t+A t)
    (kill:∀l:List Bool,3≤l.length→∀x:W,f (word A N l x)=0):
    f (N (N w))=0 ∧ f (N (A w))+f (A (N w))=0 ∧ f (A (A w))=0:=by
  have k(x:W)(a b c:Bool):
      f (letter A N a (letter A N b (letter A N c x)))=0:=by
    simpa [word,Module.End.mul_apply] using kill [a,b,c] (by simp) x
  have kNNN(x:W):f (N (N (N x)))=0:=k x false false false
  have kNNA(x:W):f (N (N (A x)))=0:=k x false false true
  have kNAN(x:W):f (N (A (N x)))=0:=k x false true false
  have kNAA(x:W):f (N (A (A x)))=0:=k x false true true
  have kANN(x:W):f (A (N (N x)))=0:=k x true false false
  have kANA(x:W):f (A (N (A x)))=0:=k x true false true
  have kAAN(x:W):f (A (A (N x)))=0:=k x true true false
  have kAAA(x:W):f (A (A (A x)))=0:=k x true true true
  have y0:=congrArg f (hy 0)
  have y1:=congrArg f (hy 1)
  have y2:=congrArg f (hy 2)
  simp [seedRows2,seedY2,Module.End.mul_apply,LinearMap.add_apply,map_add,map_smul,
    smul_add,kNNN,kNNA,kNAN,kANN,-smul_eq_zero] at y0 y1 y2
  have iNN:=congrArg (fun x:W=>f (N (N x))) hi
  have iNA:=congrArg (fun x:W=>f (N (A x))) hi
  have iAN:=congrArg (fun x:W=>f (A (N x))) hi
  have iAA:=congrArg (fun x:W=>f (A (A x))) hi
  simp [map_add,map_smul,kNNN,kNNA,kNAN,kNAA,kANN,kANA,kAAN,kAAA] at iNN iNA iAN iAA
  have hNN:f (N (N w))=0:=by linear_combination (norm:=module) iNN-y0
  have hC:f (N (A w))+f (A (N w))=0:=by
    linear_combination (norm:=module) iNA+iAN-y1+(2:K) • hNN
  have hAA:f (A (A w))=0:=by
    linear_combination (norm:=module) iAA-y2-hNN+(2:K) • hC
  exact ⟨hNN,hC,hAA⟩

/-- Length-four tails killed by prefix imply length-three tails on w
killed, without any dimension hypothesis or extra polynomial row. -/
theorem triple (A N f:E)(rel:Relations A N 1 0)(v w t:W)
    (hy:∀i:Fin 6,seedRows2 A N 0 (-1) v w i=0)
    (hi:w+(2:K) • v=N t+A t)
    (kill:∀l:List Bool,4≤l.length→∀x:W,f (word A N l x)=0):
    ∀a b c:Bool,f (letter A N a (letter A N b (letter A N c w)))=0:=by
  have killN(l:List Bool)(hl:3≤l.length)(x:W):
      (f*N) (word A N l x)=0:=by
    simpa [word,letter,Module.End.mul_apply] using kill (false::l) (by simp;omega) x
  have killA(l:List Bool)(hl:3≤l.length)(x:W):
      (f*A) (word A N l x)=0:=by
    simpa [word,letter,Module.End.mul_apply] using kill (true::l) (by simp;omega) x
  obtain ⟨nnn,nc,naa⟩:=pair A N (f*N) v w t hy hi killN
  obtain ⟨ann,ac,aaa⟩:=pair A N (f*A) v w t hy hi killA
  simp only [Module.End.mul_apply] at nnn nc naa ann ac aaa
  have k(x:W)(a b c d:Bool):
      f (letter A N a (letter A N b (letter A N c (letter A N d x))))=0:=by
    simpa [word,Module.End.mul_apply] using kill [a,b,c,d] (by simp) x
  have kNNNN(x:W):f (N (N (N (N x))))=0:=k x false false false false
  have kNNAA(x:W):f (N (N (A (A x))))=0:=k x false false true true
  have kNANA(x:W):f (N (A (N (A x))))=0:=k x false true false true
  have kNAAN(x:W):f (N (A (A (N x))))=0:=k x false true true false
  have kANNA(x:W):f (A (N (N (A x))))=0:=k x true false false true
  have kANAN(x:W):f (A (N (A (N x))))=0:=k x true false true false
  have kAANN(x:W):f (A (A (N (N x))))=0:=k x true true false false
  have r2:=congrArg (fun g:E=>f (g w)) rel.R2
  have r4:=congrArg (fun g:E=>f (g w)) rel.R4
  simp [Module.End.mul_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,
    map_smul,map_add,kNNNN,kNNAA,kNANA,kNAAN,kANNA,kANAN,kAANN] at r2 r4
  have nna:f (N (N (A w)))=0:=by linear_combination (norm:=module) r2-nnn
  have aan:f (A (A (N w)))=0:=by linear_combination (norm:=module) r4-aaa
  have nan:f (N (A (N w)))=0:=by linear_combination (norm:=module) nc-nna
  have ana:f (A (N (A w)))=0:=by linear_combination (norm:=module) ac-aan
  intro a b c
  cases a <;> cases b <;> cases c <;> simp [letter]
  all_goals first | exact nnn | exact nna | exact nan | exact naa | exact ann | exact ana | exact aan | exact aaa

/-- Raw-length annihilation on the two generating seeds suffices globally. -/
theorem length_of_generators (A N:E)(v w:W)(gen:Gen A N v w)(k:ℕ)
    (hv:∀l:List Bool,k≤l.length→word A N l v=0)
    (hw:∀l:List Bool,k≤l.length→word A N l w=0):
    ∀l:List Bool,k≤l.length→word A N l=0:=by
  let S:Submodule K W:={
    carrier:={x|∀l:List Bool,k≤l.length→word A N l x=0}
    zero_mem':=by intro l hl;exact map_zero _
    add_mem':=by intro x y hx hy l hl;rw [map_add,hx _ hl,hy _ hl,zero_add]
    smul_mem':=by intro c x hx l hl;rw [map_smul,hx _ hl,smul_zero]}
  have stable:Stable A N S:=by
    constructor
    · intro x hx l hl
      have hh:=hx (l++[true]) (by simp;omega)
      rw [word_append] at hh
      simpa [word,letter,Module.End.mul_apply] using hh
    · intro x hx l hl
      have hh:=hx (l++[false]) (by simp;omega)
      rw [word_append] at hh
      simpa [word,letter,Module.End.mul_apply] using hh
  have hS:=gen S stable hv hw
  intro l hl
  ext x
  have hx:x∈S:=by rw [hS];exact Submodule.mem_top
  exact hx _ hl

theorem descend (A N:E)(rel:Relations A N 1 0)(v w t:W)
    (hy:∀i:Fin 6,seedRows2 A N 0 (-1) v w i=0)
    (hi:w+(2:K) • v=N t+A t)(hTwo:(2:K)≠0)
    (gen:Gen A N v w)(k:ℕ)(hk:3≤k)
    (long:∀l:List Bool,k+1≤l.length→word A N l=0):
    ∀l:List Bool,k≤l.length→word A N l=0:=by
  have hw(l:List Bool)(hl:k≤l.length):word A N l w=0:=by
    by_cases hh:k+1≤l.length
    · rw [long l hh,LinearMap.zero_apply]
    have he:l.length=k:=by omega
    let p:=l.take (k-3)
    let q:=l.drop (k-3)
    have hp:p.length=k-3:=by simp [p,he,Nat.min_eq_left (by omega: k-3≤k)]
    have hq:q.length=3:=by simp [q,he] <;> omega
    have split:p++q=l:=List.take_append_drop _ _
    let f:=word A N p
    have kill(s:List Bool)(hs:4≤s.length)(x:W): f (word A N s x)=0:=by
      have h:=long (p++s) (by simp [hp];omega)
      rw [word_append] at h
      exact congrArg (fun g:E=>g x) h
    rcases q with _|⟨a,q⟩
    · simp at hq
    rcases q with _|⟨b,q⟩
    · simp at hq
    rcases q with _|⟨c,q⟩
    · simp at hq
    rcases q with _|⟨d,q⟩
    · rw [←split,word_append]
      simpa [word,Module.End.mul_apply,f] using triple A N f rel v w t hy hi kill a b c
    · simp at hq
  have hv(l:List Bool)(hl:k≤l.length):word A N l v=0:=by
    have hh:=congrArg (fun x:W=>word A N l x) hi
    have hA:=long (l++[true]) (by simp;omega)
    have hN:=long (l++[false]) (by simp;omega)
    rw [word_append] at hA hN
    have hAz:word A N l (A t)=0:=by
      simpa [word,letter,Module.End.mul_apply] using congrArg (fun g:E=>g t) hA
    have hNz:word A N l (N t)=0:=by
      simpa [word,letter,Module.End.mul_apply] using congrArg (fun g:E=>g t) hN
    rw [map_add,map_smul,map_add,hw l hl,hAz,hNz,zero_add,add_zero] at hh
    exact (smul_eq_zero.mp hh).resolve_left hTwo
  exact length_of_generators A N v w gen k hv hw

/-- Actual old seven-letter bound suffices, without any matrix dimension
cap or new certificate search. The idempotency relation kills all words
of length at least three and the two-A quadratic seed. -/
theorem words (A N:E)(rel:Relations A N 1 0)(v w t:W)
    (hy:∀i:Fin 6,seedRows2 A N 0 (-1) v w i=0)
    (hi:w+(2:K) • v=N t+A t)(hTwo:(2:K)≠0)
    (gen:Gen A N v w)
    (long:∀l:List Bool,7≤l.length→word A N l=0):
    (∀l:List Bool,3≤l.length→word A N l=0) ∧ A (A w)=0:=by
  have h6:=descend A N rel v w t hy hi hTwo gen 6 (by decide) long
  have h5:=descend A N rel v w t hy hi hTwo gen 5 (by decide) h6
  have h4:=descend A N rel v w t hy hi hTwo gen 4 (by decide) h5
  have h3:=descend A N rel v w t hy hi hTwo gen 3 (by decide) h4
  refine ⟨h3,?_⟩
  have hh:=pair A N (1:E) v w t hy hi (fun l hl x=>by rw [h3 l hl,LinearMap.zero_apply];simp)
  simpa using hh.2.2

theorem sharp_three_words (A N:E)(rel:Relations A N 1 0)(v w t:W)
    (hy:∀i:Fin 6,seedRows2 A N 0 (-1) v w i=0)
    (hi:w+(2:K) • v=N t+A t)(hTwo:(2:K)≠0)
    (gen:Gen A N v w)
    (long:∀l:List Bool,7≤l.length→word A N l=0):
    (∀l:List Bool,3≤l.count true→word A N l=0) ∧
    (∀l:List Bool,2≤l.count true→word A N l w=0):=by
  obtain ⟨h3,hAA⟩:=words A N rel v w t hy hi hTwo gen long
  constructor
  · intro l hl
    match l with
    | []=>simp at hl
    | [a]=>cases a <;> simp at hl
    | [a,b]=>cases a <;> cases b <;> simp at hl
    | a::b::c::l=>exact h3 _ (by simp)
  · intro l hl
    match l with
    | []=>simp at hl
    | [a]=>cases a <;> simp at hl
    | [a,b]=>cases a <;> cases b <;> simp at hl
             simpa [word,letter,Module.End.mul_apply] using hAA
    | a::b::c::l=>rw [h3 _ (by simp),LinearMap.zero_apply]

#print axioms sharp_three_words
#print axioms pair
#print axioms triple
#print axioms descend
#print axioms words
end RankFiveQ1IdempotentD0