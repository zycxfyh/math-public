/- STATIC untrusted witness templates. Each route was generated from a
   canonical first-augmentable prefix and then extended by untouched
   later positions. Correctness is checked by actual RouteOK, not trusted
   labels, DFS output, or externally computed assertions. -/
import FCSTFourCore
namespace FCSTFour

def templates : List (List Token) := [
  -- pattern 0101
  [.inl 0,.inr 0,.inl 2,.inl 1,.inr 1,.inl 3,.inl 4,.inl 5,.inl 6,.inl 7],
  -- pattern 01021
  [.inl 0,.inr 0,.inl 2,.inl 1,.inr 1,.inl 4,.inl 5,.inl 6,.inl 7],
  -- pattern 01201
  [.inl 0,.inr 0,.inl 3,.inl 2,.inl 1,.inr 1,.inl 4,.inl 5,.inl 6,.inl 7],
  -- pattern 01202
  [.inl 0,.inr 0,.inl 3,.inl 2,.inr 2,.inl 4,.inl 5,.inl 6,.inl 7],
  -- pattern 01212
  [.inl 0,.inl 1,.inr 1,.inl 3,.inl 2,.inr 2,.inl 4,.inl 5,.inl 6,.inl 7],
  -- pattern 010201
  [.inl 0,.inr 0,.inl 4,.inl 3,.inl 2,.inl 1,.inr 1,.inl 5,.inl 6,.inl 7],
  -- pattern 010202
  [.inl 0,.inl 1,.inl 2,.inr 0,.inl 4,.inl 3,.inr 3,.inl 5,.inl 6,.inl 7],
  -- pattern 012031
  [.inl 0,.inr 0,.inl 3,.inl 2,.inl 1,.inr 1,.inl 5,.inl 6,.inl 7],
  -- pattern 012101
  [.inl 0,.inr 0,.inl 4,.inl 3,.inl 2,.inl 1,.inr 1,.inl 5,.inl 6,.inl 7],
  -- pattern 012102
  [.inl 0,.inr 0,.inl 4,.inl 3,.inr 1,.inl 1,.inl 2,.inr 2,.inl 5,.inl 6,.inl 7],
  -- pattern 012132
  [.inl 0,.inl 1,.inr 1,.inl 3,.inl 2,.inr 2,.inl 5,.inl 6,.inl 7],
  -- pattern 012301
  [.inl 0,.inr 0,.inl 4,.inl 3,.inl 2,.inl 1,.inr 1,.inl 5,.inl 6,.inl 7],
  -- pattern 012302
  [.inl 0,.inr 0,.inl 4,.inl 3,.inl 2,.inr 2,.inl 5,.inl 6,.inl 7],
  -- pattern 012312
  [.inl 0,.inl 1,.inr 1,.inl 4,.inl 3,.inl 2,.inr 2,.inl 5,.inl 6,.inl 7],
  -- pattern 012313
  [.inl 0,.inl 1,.inr 1,.inl 4,.inl 3,.inr 3,.inl 5,.inl 6,.inl 7],
  -- pattern 012323
  [.inl 0,.inl 1,.inl 2,.inr 2,.inl 4,.inl 3,.inr 3,.inl 5,.inl 6,.inl 7],
  -- pattern 0102031
  [.inl 0,.inr 0,.inl 4,.inl 3,.inl 2,.inl 1,.inr 1,.inl 6,.inl 7],
  -- pattern 0102032
  [.inl 0,.inl 1,.inl 2,.inr 0,.inl 4,.inl 3,.inr 3,.inl 6,.inl 7],
  -- pattern 0102301
  [.inl 0,.inr 0,.inl 5,.inl 4,.inl 3,.inl 2,.inl 1,.inr 1,.inl 6,.inl 7],
  -- pattern 0102302
  [.inl 0,.inl 1,.inl 2,.inr 0,.inl 5,.inl 4,.inl 3,.inr 3,.inl 6,.inl 7],
  -- pattern 0102303
  [.inl 0,.inl 1,.inl 2,.inr 0,.inl 5,.inl 4,.inr 4,.inl 6,.inl 7],
  -- pattern 0102310
  [.inl 0,.inl 1,.inr 1,.inl 5,.inl 4,.inl 3,.inl 2,.inr 0,.inl 6,.inl 7],
  -- pattern 0102312
  [.inl 0,.inr 0,.inl 2,.inl 1,.inr 1,.inl 5,.inl 4,.inl 3,.inr 3,.inl 6,.inl 7],
  -- pattern 0102313
  [.inl 0,.inr 0,.inl 2,.inl 1,.inr 1,.inl 5,.inl 4,.inr 4,.inl 6,.inl 7],
  -- pattern 0102323
  [.inl 0,.inl 1,.inl 2,.inl 3,.inr 3,.inl 5,.inl 4,.inr 4,.inl 6,.inl 7],
  -- pattern 0120301
  [.inl 0,.inr 0,.inl 5,.inl 4,.inl 3,.inl 2,.inl 1,.inr 1,.inl 6,.inl 7],
  -- pattern 0120302
  [.inl 0,.inr 0,.inl 5,.inl 4,.inl 3,.inl 2,.inr 2,.inl 6,.inl 7],
  -- pattern 0120303
  [.inl 0,.inl 1,.inl 2,.inl 3,.inr 0,.inl 5,.inl 4,.inr 4,.inl 6,.inl 7],
  -- pattern 0120320
  [.inl 0,.inl 1,.inl 2,.inr 2,.inl 5,.inl 4,.inl 3,.inr 0,.inl 6,.inl 7],
  -- pattern 0120321
  [.inl 0,.inr 0,.inl 3,.inl 4,.inl 5,.inr 2,.inl 2,.inl 1,.inr 1,.inl 6,.inl 7],
  -- pattern 0120323
  [.inl 0,.inr 0,.inl 3,.inl 2,.inr 2,.inl 5,.inl 4,.inr 4,.inl 6,.inl 7],
  -- pattern 0121031
  [.inl 0,.inr 0,.inl 4,.inl 3,.inl 2,.inl 1,.inr 1,.inl 6,.inl 7],
  -- pattern 0121032
  [.inl 0,.inr 0,.inl 4,.inl 3,.inr 1,.inl 1,.inl 2,.inr 2,.inl 6,.inl 7],
  -- pattern 0121301
  [.inl 0,.inr 0,.inl 5,.inl 4,.inl 3,.inl 2,.inl 1,.inr 1,.inl 6,.inl 7],
  -- pattern 0121302
  [.inl 0,.inr 0,.inl 5,.inl 4,.inl 3,.inr 1,.inl 1,.inl 2,.inr 2,.inl 6,.inl 7],
  -- pattern 0121312
  [.inl 0,.inl 1,.inr 1,.inl 5,.inl 4,.inl 3,.inl 2,.inr 2,.inl 6,.inl 7],
  -- pattern 0121313
  [.inl 0,.inl 1,.inl 2,.inl 3,.inr 1,.inl 5,.inl 4,.inr 4,.inl 6,.inl 7],
  -- pattern 0123030
  [.inl 0,.inl 1,.inl 2,.inl 3,.inr 3,.inl 5,.inl 4,.inr 0,.inl 6,.inl 7],
  -- pattern 0123031
  [.inl 0,.inr 0,.inl 4,.inl 5,.inr 3,.inl 3,.inl 2,.inl 1,.inr 1,.inl 6,.inl 7],
  -- pattern 0123032
  [.inl 0,.inr 0,.inl 4,.inl 5,.inr 3,.inl 3,.inl 2,.inr 2,.inl 6,.inl 7],
  -- pattern 0123101
  [.inl 0,.inr 0,.inl 5,.inl 4,.inl 3,.inl 2,.inl 1,.inr 1,.inl 6,.inl 7],
  -- pattern 0123102
  [.inl 0,.inr 0,.inl 5,.inl 4,.inr 1,.inl 1,.inl 2,.inr 2,.inl 6,.inl 7],
  -- pattern 0123103
  [.inl 0,.inr 0,.inl 5,.inl 4,.inr 1,.inl 1,.inl 2,.inl 3,.inr 3,.inl 6,.inl 7],
  -- pattern 0123201
  [.inl 0,.inr 0,.inl 5,.inl 4,.inl 3,.inl 2,.inl 1,.inr 1,.inl 6,.inl 7],
  -- pattern 0123202
  [.inl 0,.inr 0,.inl 5,.inl 4,.inl 3,.inl 2,.inr 2,.inl 6,.inl 7],
  -- pattern 0123203
  [.inl 0,.inr 0,.inl 5,.inl 4,.inr 2,.inl 2,.inl 3,.inr 3,.inl 6,.inl 7],
  -- pattern 0123212
  [.inl 0,.inl 1,.inr 1,.inl 5,.inl 4,.inl 3,.inl 2,.inr 2,.inl 6,.inl 7],
  -- pattern 0123213
  [.inl 0,.inl 1,.inr 1,.inl 5,.inl 4,.inr 2,.inl 2,.inl 3,.inr 3,.inl 6,.inl 7],
  -- pattern 01020301
  [.inl 0,.inr 0,.inl 6,.inl 5,.inl 4,.inl 3,.inl 2,.inl 1,.inr 1,.inl 7],
  -- pattern 01020302
  [.inl 0,.inl 1,.inl 2,.inr 0,.inl 6,.inl 5,.inl 4,.inl 3,.inr 3,.inl 7],
  -- pattern 01020303
  [.inl 0,.inl 1,.inl 2,.inl 3,.inl 4,.inr 0,.inl 6,.inl 5,.inr 5,.inl 7],
  -- pattern 01023201
  [.inl 0,.inr 0,.inl 6,.inl 5,.inl 4,.inl 3,.inl 2,.inl 1,.inr 1,.inl 7],
  -- pattern 01023202
  [.inl 0,.inl 1,.inl 2,.inr 0,.inl 6,.inl 5,.inl 4,.inl 3,.inr 3,.inl 7],
  -- pattern 01023203
  [.inl 0,.inl 1,.inl 2,.inr 0,.inl 6,.inl 5,.inr 3,.inl 3,.inl 4,.inr 4,.inl 7],
  -- pattern 01023210
  [.inl 0,.inl 1,.inr 1,.inl 6,.inl 5,.inl 4,.inl 3,.inl 2,.inr 0,.inl 7],
  -- pattern 01023212
  [.inl 0,.inr 0,.inl 2,.inl 1,.inr 1,.inl 6,.inl 5,.inl 4,.inl 3,.inr 3,.inl 7],
  -- pattern 01023213
  [.inl 0,.inr 0,.inl 2,.inl 1,.inr 1,.inl 6,.inl 5,.inr 3,.inl 3,.inl 4,.inr 4,.inl 7],
  -- pattern 01210301
  [.inl 0,.inr 0,.inl 6,.inl 5,.inl 4,.inl 3,.inl 2,.inl 1,.inr 1,.inl 7],
  -- pattern 01210302
  [.inl 0,.inr 0,.inl 6,.inl 5,.inl 4,.inl 3,.inr 1,.inl 1,.inl 2,.inr 2,.inl 7],
  -- pattern 01210303
  [.inl 0,.inl 1,.inl 2,.inl 3,.inl 4,.inr 0,.inl 6,.inl 5,.inr 5,.inl 7],
  -- pattern 01213030
  [.inl 0,.inl 1,.inl 2,.inl 3,.inl 4,.inr 4,.inl 6,.inl 5,.inr 0,.inl 7],
  -- pattern 01213031
  [.inl 0,.inr 0,.inl 5,.inl 6,.inr 4,.inl 4,.inl 3,.inl 2,.inl 1,.inr 1,.inl 7],
  -- pattern 01213032
  [.inl 0,.inr 0,.inl 5,.inl 6,.inr 4,.inl 4,.inl 3,.inr 1,.inl 1,.inl 2,.inr 2,.inl 7],
  -- pattern 01213101
  [.inl 0,.inr 0,.inl 6,.inl 5,.inl 4,.inl 3,.inl 2,.inl 1,.inr 1,.inl 7],
  -- pattern 01213102
  [.inl 0,.inr 0,.inl 6,.inl 5,.inl 4,.inl 3,.inr 1,.inl 1,.inl 2,.inr 2,.inl 7],
  -- pattern 01213103
  [.inl 0,.inr 0,.inl 6,.inl 5,.inr 1,.inl 1,.inl 2,.inl 3,.inl 4,.inr 4,.inl 7],
  -- pattern 01232101
  [.inl 0,.inr 0,.inl 6,.inl 5,.inl 4,.inl 3,.inl 2,.inl 1,.inr 1,.inl 7],
  -- pattern 01232102
  [.inl 0,.inr 0,.inl 6,.inl 5,.inr 1,.inl 1,.inl 2,.inl 3,.inl 4,.inr 2,.inl 7],
  -- pattern 01232103
  [.inl 0,.inr 0,.inl 6,.inl 5,.inr 1,.inl 1,.inl 2,.inr 2,.inl 4,.inl 3,.inr 3,.inl 7]
]

theorem template_count : templates.length = 69 := by decide +kernel

def Covered (w : Fin 8 → Fin 4) : Prop :=
  templates.any (fun p => decide (RouteOK w p)) = true
instance (w : Fin 8 → Fin 4) : Decidable (Covered w) := by unfold Covered; infer_instance

end FCSTFour
