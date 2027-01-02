/- One extracted proof tree, not the forty-word catalogue.
   The source is data only; the accepted result must reduce the actual
   Lean checker. Branches with .dead are only accepted after rejection. -/
import FCSSWSevenTree

namespace FCSSWSevenCert
open FCSSWStrictCycle FCSSWSeven

def pilotWord : Word := #v[0,0,0,0,0,1,1]

def pilotTree : ProofTree :=
  .reach 4 0
    .dead
    (.reach 5 1
      .dead
      (.arc 1 6
        .dead
        .dead
        .dead
        .dead
        (.reach 2 6
          .dead
          .dead
          (.reach 4 1
            .dead
            (.reach 5 2
              .dead
              (.arc 2 6
                .dead
                .dead
                .dead
                .dead
                (.cut 3 3 #v[56,8,40])
                (.cut 3 3 #v[56,8,40]))
              .dead)
            .dead))
        (.arc 1 5
          .dead
          .dead
          .dead
          .dead
          (.reach 2 6
            .dead
            (.arc 2 6
              .dead
              .dead
              .dead
              .dead
              (.cut 3 3 #v[56,8,40])
              (.reach 3 1
                .dead
                (.arc 3 6
                  .dead
                  .dead
                  .dead
                  .dead
                  .dead
                  (.arc 4 6
                    .dead
                    .dead
                    .dead
                    .dead
                    .dead
                    .dead))
                .dead))
            .dead)
          .dead))
      .dead)
    .dead

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem pilot_checked : checkWord pilotWord pilotTree=true := by decide

theorem no_strict_pilot_word {G : Digraph P7} {c : P7→P7→Hue}
    (hT : TournamentLiteral G) (hNR : ¬ HasRainbowTriangle G c)
    (hw : ∀ i, wordAt pilotWord i=c i (i+1)) :
    ¬ (∀ i, StrictArc G c i (i+1)) :=
  fun hs => word_refuted hT hNR hs pilotWord hw pilotTree pilot_checked

end FCSSWSevenCert
