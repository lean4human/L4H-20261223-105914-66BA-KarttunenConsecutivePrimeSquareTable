import Target
import Finish
import Decode

theorem wishpool_solution : wishpool_target_prop :=
  ⟨KTable.ordered KTable.test, KTable.exactTable KTable.test⟩
