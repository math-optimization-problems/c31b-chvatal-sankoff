module

public import Chvatal31b.AutomatonCore
public import Chvatal31b.StateTables
public import Chvatal31b.EdgeTables


@[expose] public section

namespace Chvatal31b

private theorem cw_s4_c0 : checkRangeCW stateCode stateV edgePack 2320 58 = true := by decide +kernel
private theorem cw_s4_c1 : checkRangeCW stateCode stateV edgePack 2378 58 = true := by decide +kernel
private theorem cw_s4_c2 : checkRangeCW stateCode stateV edgePack 2436 58 = true := by decide +kernel
private theorem cw_s4_c3 : checkRangeCW stateCode stateV edgePack 2494 58 = true := by decide +kernel
private theorem cw_s4_c4 : checkRangeCW stateCode stateV edgePack 2552 58 = true := by decide +kernel
private theorem cw_s4_c5 : checkRangeCW stateCode stateV edgePack 2610 58 = true := by decide +kernel
private theorem cw_s4_c6 : checkRangeCW stateCode stateV edgePack 2668 58 = true := by decide +kernel
private theorem cw_s4_c7 : checkRangeCW stateCode stateV edgePack 2726 58 = true := by decide +kernel
private theorem cw_s4_c8 : checkRangeCW stateCode stateV edgePack 2784 58 = true := by decide +kernel
private theorem cw_s4_c9 : checkRangeCW stateCode stateV edgePack 2842 58 = true := by decide +kernel

theorem cw_shard_4 (u : Nat) (hlo : 2320 ≤ u) (hhi : u < 2900) :
    checkStateCW stateCode stateV edgePack u = true := by
  by_cases h0 : u < 2378
  · exact checkRangeCW_sound stateCode stateV edgePack 58 2320 cw_s4_c0 u (by omega) h0
  by_cases h1 : u < 2436
  · exact checkRangeCW_sound stateCode stateV edgePack 58 2378 cw_s4_c1 u (by omega) h1
  by_cases h2 : u < 2494
  · exact checkRangeCW_sound stateCode stateV edgePack 58 2436 cw_s4_c2 u (by omega) h2
  by_cases h3 : u < 2552
  · exact checkRangeCW_sound stateCode stateV edgePack 58 2494 cw_s4_c3 u (by omega) h3
  by_cases h4 : u < 2610
  · exact checkRangeCW_sound stateCode stateV edgePack 58 2552 cw_s4_c4 u (by omega) h4
  by_cases h5 : u < 2668
  · exact checkRangeCW_sound stateCode stateV edgePack 58 2610 cw_s4_c5 u (by omega) h5
  by_cases h6 : u < 2726
  · exact checkRangeCW_sound stateCode stateV edgePack 58 2668 cw_s4_c6 u (by omega) h6
  by_cases h7 : u < 2784
  · exact checkRangeCW_sound stateCode stateV edgePack 58 2726 cw_s4_c7 u (by omega) h7
  by_cases h8 : u < 2842
  · exact checkRangeCW_sound stateCode stateV edgePack 58 2784 cw_s4_c8 u (by omega) h8
  exact checkRangeCW_sound stateCode stateV edgePack 58 2842 cw_s4_c9 u (by omega) hhi

end Chvatal31b
