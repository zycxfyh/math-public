/- Exact word08 live leaf at path r_5_5, 38 live nodes. -/
import FCSSWSevenStateJoin
namespace FCSSWSevenCert

def word08State55 : State :=
  ⟨#v[#v[none,some 0,none,none,none,none,none],
      #v[none,none,some 0,none,none,none,none],
      #v[none,none,none,some 0,none,none,none],
      #v[none,none,none,none,some 0,none,none],
      #v[some 2,none,none,none,none,some 1,none],
      #v[some 2,none,none,none,none,none,some 2],
      #v[some 1,none,none,none,none,none,none]],
   #v[#v[63,30,28,24,16,32,80],
      #v[1,2,4,8,48,32,65],
      #v[1,66,4,8,17,105,64]]⟩

def word08Tree55 : ProofTree :=
  .arc 4 6
    .dead
    (.reach 1 5
      (.arc 1 6
        .dead
        .dead
        .dead
        .dead
        (.reach 2 6
          .dead
          .dead
          (.arc 1 5
            .dead
            .dead
            .dead
            .dead
            (.cut 2 4 #v[60,4,20])
            (.cut 2 4 #v[60,4,20])))
        (.reach 2 6
          .dead
          (.arc 1 4
            .dead
            .dead
            .dead
            .dead
            (.cut 1 5 #v[62,2,2])
            (.cut 1 5 #v[62,2,2]))
          .dead))
      (.arc 1 6
        .dead
        .dead
        .dead
        (.arc 1 5
          .dead
          .dead
          .dead
          .dead
          (.cut 2 3 #v[28,4,20])
          (.reach 2 5
            .dead
            (.arc 1 4
              .dead
              .dead
              .dead
              .dead
              (.cut 0 5 #v[31,1,5])
              (.cut 0 5 #v[31,1,5]))
            .dead))
        .dead
        (.reach 2 6
          .dead
          (.reach 5 2
            .dead
            .dead
            (.arc 1 4
              .dead
              .dead
              .dead
              .dead
              (.cut 1 5 #v[62,2,2])
              (.cut 1 5 #v[62,2,2])))
          .dead))
      .dead)
    (.reach 1 5
      (.arc 1 6
        .dead
        .dead
        .dead
        .dead
        (.reach 2 6
          .dead
          .dead
          (.arc 1 4
            .dead
            .dead
            .dead
            .dead
            (.cut 1 5 #v[62,2,2])
            (.cut 1 5 #v[62,2,2])))
        (.cut 2 4 #v[60,52,4]))
      (.arc 1 6
        .dead
        .dead
        .dead
        (.arc 1 5
          .dead
          .dead
          .dead
          .dead
          (.cut 2 3 #v[28,4,20])
          (.reach 2 5
            .dead
            (.arc 1 4
              .dead
              .dead
              .dead
              .dead
              (.cut 0 5 #v[31,1,5])
              (.cut 0 5 #v[31,1,5]))
            .dead))
        .dead
        (.cut 2 4 #v[60,52,4]))
      .dead)
    .dead
    .dead
    .dead

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem word08_block55_checked : checkTree word08State55 word08Tree55=true := by decide

end FCSSWSevenCert
