module

public import Chvatal31b.CWShard0
public import Chvatal31b.CWShard1
public import Chvatal31b.CWShard2
public import Chvatal31b.CWShard3
public import Chvatal31b.CWShard4
public import Chvatal31b.CWShard5
public import Chvatal31b.CWShard6
public import Chvatal31b.CWShard7


@[expose] public section

namespace Chvatal31b

theorem cw_all_states (u : Nat) (hu : u < numStates) :
    checkStateCW stateCode stateV edgePack u = true := by
  by_cases h0 : u < 580
  · exact cw_shard_0 u (by omega) h0
  by_cases h1 : u < 1160
  · exact cw_shard_1 u (by omega) h1
  by_cases h2 : u < 1740
  · exact cw_shard_2 u (by omega) h2
  by_cases h3 : u < 2320
  · exact cw_shard_3 u (by omega) h3
  by_cases h4 : u < 2900
  · exact cw_shard_4 u (by omega) h4
  by_cases h5 : u < 3480
  · exact cw_shard_5 u (by omega) h5
  by_cases h6 : u < 4060
  · exact cw_shard_6 u (by omega) h6
  exact cw_shard_7 u (by omega) hu

end Chvatal31b
