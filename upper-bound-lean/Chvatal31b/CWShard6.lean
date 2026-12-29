module

public import Chvatal31b.AutomatonCore
public import Chvatal31b.StateTables
public import Chvatal31b.EdgeTables


@[expose] public section

namespace Chvatal31b

private theorem cw_s6_c0 : checkRangeCW stateCode stateV edgePack 3480 58 = true := by decide +kernel
private theorem cw_s6_c1 : checkRangeCW stateCode stateV edgePack 3538 58 = true := by decide +kernel
private theorem cw_s6_c2 : checkRangeCW stateCode stateV edgePack 3596 58 = true := by decide +kernel
private theorem cw_s6_c3 : checkRangeCW stateCode stateV edgePack 3654 58 = true := by decide +kernel
private theorem cw_s6_c4 : checkRangeCW stateCode stateV edgePack 3712 58 = true := by decide +kernel
private theorem cw_s6_c5 : checkRangeCW stateCode stateV edgePack 3770 58 = true := by decide +kernel
private theorem cw_s6_c6 : checkRangeCW stateCode stateV edgePack 3828 58 = true := by decide +kernel
private theorem cw_s6_c7 : checkRangeCW stateCode stateV edgePack 3886 58 = true := by decide +kernel
private theorem cw_s6_c8 : checkRangeCW stateCode stateV edgePack 3944 58 = true := by decide +kernel
private theorem cw_s6_c9 : checkRangeCW stateCode stateV edgePack 4002 58 = true := by decide +kernel

theorem cw_shard_6 (u : Nat) (hlo : 3480 ≤ u) (hhi : u < 4060) :
    checkStateCW stateCode stateV edgePack u = true := by
  by_cases h0 : u < 3538
  · exact checkRangeCW_sound stateCode stateV edgePack 58 3480 cw_s6_c0 u (by omega) h0
  by_cases h1 : u < 3596
  · exact checkRangeCW_sound stateCode stateV edgePack 58 3538 cw_s6_c1 u (by omega) h1
  by_cases h2 : u < 3654
  · exact checkRangeCW_sound stateCode stateV edgePack 58 3596 cw_s6_c2 u (by omega) h2
  by_cases h3 : u < 3712
  · exact checkRangeCW_sound stateCode stateV edgePack 58 3654 cw_s6_c3 u (by omega) h3
  by_cases h4 : u < 3770
  · exact checkRangeCW_sound stateCode stateV edgePack 58 3712 cw_s6_c4 u (by omega) h4
  by_cases h5 : u < 3828
  · exact checkRangeCW_sound stateCode stateV edgePack 58 3770 cw_s6_c5 u (by omega) h5
  by_cases h6 : u < 3886
  · exact checkRangeCW_sound stateCode stateV edgePack 58 3828 cw_s6_c6 u (by omega) h6
  by_cases h7 : u < 3944
  · exact checkRangeCW_sound stateCode stateV edgePack 58 3886 cw_s6_c7 u (by omega) h7
  by_cases h8 : u < 4002
  · exact checkRangeCW_sound stateCode stateV edgePack 58 3944 cw_s6_c8 u (by omega) h8
  exact checkRangeCW_sound stateCode stateV edgePack 58 4002 cw_s6_c9 u (by omega) hhi

end Chvatal31b
