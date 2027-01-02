/- Exact word08 live leaf at path r_4, 47 live nodes. -/
import FCSSWSevenStateJoin
namespace FCSSWSevenCert

def word08State4 : State :=
  ⟨#v[#v[none,some 0,none,none,none,none,none],
      #v[none,none,some 0,none,none,none,none],
      #v[none,none,none,some 0,none,none,none],
      #v[none,none,none,none,some 0,none,none],
      #v[none,none,none,none,none,some 1,none],
      #v[some 1,none,none,none,none,none,some 2],
      #v[some 1,none,none,none,none,none,none]],
   #v[#v[63,30,28,24,16,32,80],
      #v[1,2,4,8,49,33,65],
      #v[1,66,4,8,16,104,64]]⟩

def word08Tree4 : ProofTree :=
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
      .dead
      (.reach 3 0
        .dead
        (.reach 4 1
          .dead
          (.arc 1 6
            .dead
            .dead
            .dead
            (.arc 1 4
              (.arc 1 5
                .dead
                .dead
                .dead
                .dead
                (.cut 2 3 #v[28,4,20])
                .dead)
              .dead
              .dead
              .dead
              (.cut 1 4 #v[30,2,2])
              .dead)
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
            .dead)
          .dead)
        .dead))
    (.arc 0 4
      .dead
      .dead
      .dead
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
            (.arc 1 4
              .dead
              .dead
              .dead
              .dead
              (.cut 1 5 #v[62,2,2])
              (.cut 1 5 #v[62,2,2])))
          (.cut 2 4 #v[60,52,4]))
        .dead
        (.reach 3 0
          .dead
          (.reach 4 1
            .dead
            (.arc 0 3
              (.cut 1 5 #v[62,2,10])
              .dead
              .dead
              .dead
              (.cut 1 5 #v[62,2,2])
              .dead)
            .dead)
          .dead))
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
        .dead
        (.reach 3 0
          .dead
          (.reach 4 1
            .dead
            (.arc 0 3
              (.cut 1 5 #v[62,2,10])
              .dead
              .dead
              .dead
              (.cut 1 5 #v[62,2,2])
              .dead)
            .dead)
          .dead)))
    .dead
    .dead
    .dead

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem word08_block4_checked : checkTree word08State4 word08Tree4=true := by decide

end FCSSWSevenCert
