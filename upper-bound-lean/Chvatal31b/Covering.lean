module

public import Chvatal31b.Equivariance
public import Chvatal31b.Endgame
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases


@[expose] public section

namespace Chvatal31b

local infixl:50 " <+ " => List.Sublist

private lemma bit_zero_or_one (x : Nat) : (x &&& 1) = 0 ∨ (x &&& 1) = 1 := by
  have h : (x &&& 1) < 2 := by rw [Nat.and_one_is_mod]; omega
  omega

private lemma bit4_mask_zero (P : Fin 4 → Prop) [∀ k, Decidable (P k)] (c : Fin 4) (h : ¬P c) :
    ((((if P 0 then 1 else 0) ||| (if P 1 then 2 else 0) ||| (if P 2 then 4 else 0) ||| (if P 3 then 8 else 0)) >>> c.val) &&& 1) = 0 := by
  rcases c with ⟨k, hk⟩
  interval_cases k
  · change ¬P 0 at h; dsimp only; rw [ite_eq_right h]; split_ifs <;> decide
  · change ¬P 1 at h; dsimp only; rw [ite_eq_right h]; split_ifs <;> decide
  · change ¬P 2 at h; dsimp only; rw [ite_eq_right h]; split_ifs <;> decide
  · change ¬P 3 at h; dsimp only; rw [ite_eq_right h]; split_ifs <;> decide

private lemma take_sublist_take {α : Type*} (L : List α) {a b : ℕ} (h : a ≤ b) :
    L.take a <+ L.take b := by
  rw [show a = min a b from (min_eq_left h).symm, ← List.take_take]
  exact List.take_sublist a _


structure RawState where
  ax0 : Nat
  ax1 : Nat
  ax2 : Nat
  ax3 : Nat
  ax4 : Nat
  xl0 : Nat
  xl1 : Nat
  xl2 : Nat
  xl3 : Nat
  ay0 : Nat
  ay1 : Nat
  ay2 : Nat
  ay3 : Nat
  yl0 : Nat
  yl1 : Nat
  yl2 : Nat
  vm : Nat
  um : Nat

def rawValid (r : RawState) : Prop :=
  r.ax4 = 4 ∧
  r.ax3 ≤ r.ax4 ∧ r.ax4 ≤ r.ax3 + 1 ∧
  r.ax2 ≤ r.ax3 ∧ r.ax3 ≤ r.ax2 + 1 ∧
  r.ax1 ≤ r.ax2 ∧ r.ax2 ≤ r.ax1 + 1 ∧
  r.ax0 ≤ r.ax1 ∧ r.ax1 ≤ r.ax0 + 1 ∧
  r.ay3 = 3 ∧
  r.ay2 ≤ r.ay3 ∧ r.ay3 ≤ r.ay2 + 1 ∧
  r.ay1 ≤ r.ay2 ∧ r.ay2 ≤ r.ay1 + 1 ∧
  r.ay0 ≤ r.ay1 ∧ r.ay1 ≤ r.ay0 + 1 ∧
  r.xl0 < 4 ∧ r.xl1 < 4 ∧ r.xl2 < 4 ∧ r.xl3 < 4 ∧
  r.yl0 < 4 ∧ r.yl1 < 4 ∧ r.yl2 < 4 ∧
  r.vm < 16 ∧ r.um < 16

def rawAx0' (r : RawState) : Nat :=
  if (r.ax0 == r.ax1) && (r.ax2 == r.ax1 + 1) then r.ax1 - 1 else r.ax0

def rawRf (r : RawState) : Nat :=
  extBlocked3 r.ay0 r.ay1 r.ay2 r.ay3 r.yl0 r.yl1 r.yl2

def rawCf (r : RawState) : Nat :=
  extBlocked4 (rawAx0' r) r.ax1 r.ax2 r.ax3 r.ax4 r.xl0 r.xl1 r.xl2 r.xl3

def rawNv (r : RawState) : Nat := r.vm ||| rawRf r

def rawNu (r : RawState) : Nat :=
  if r.um != 0 then (r.um ||| rawCf r ||| rawNv r) else 0

def rawCode (r : RawState) : Nat :=
  closeAndCanon r.ax0 r.ax1 r.ax2 r.ax3 r.ax4 r.xl0 r.xl1 r.xl2 r.xl3
    r.ay0 r.ay1 r.ay2 r.ay3 r.yl0 r.yl1 r.yl2 r.vm r.um

def rootRaw : RawState :=
  { ax0 := 0, ax1 := 1, ax2 := 2, ax3 := 3, ax4 := 4,
    xl0 := 0, xl1 := 0, xl2 := 0, xl3 := 0,
    ay0 := 0, ay1 := 1, ay2 := 2, ay3 := 3,
    yl0 := 0, yl1 := 0, yl2 := 0, vm := 0, um := 0 }

theorem rootRaw_valid : rawValid rootRaw := by
  unfold rawValid rootRaw; dsimp only; omega

theorem rootRaw_code : rawCode rootRaw = stateCode 0 := by
  rw [stateCode_zero]; rfl

def canonStOf (r : RawState) : Nat × Nat × Nat × Nat × Nat :=
  let ax0' := rawAx0' r
  let nv := rawNv r
  let nu := rawNu r
  let xd0 := if r.ax1 - ax0' == 1 then 1 else 0
  let xd1 := if r.ax2 - r.ax1 == 1 then 1 else 0
  let yd0 := if r.ay1 - r.ay0 == 1 then 1 else 0
  let xl0' := if xd0 == 1 then 4 else r.xl0
  let xl1' := if xd0 == 1 && xd1 == 1 then 4 else r.xl1
  let yl0' := if yd0 == 1 then 4 else r.yl0
  let st0 := (4, 4, 4, 4, 0)
  let (st, _) := mapAssign st0 xl0'
  let (st, _) := mapAssign st xl1'
  let (st, _) := mapAssign st r.xl2
  let (st, _) := mapAssign st r.xl3
  let (st, _) := mapAssign st yl0'
  let (st, _) := mapAssign st r.yl1
  let (st, _) := mapAssign st r.yl2
  let (st, _) := mapMask st nv
  (mapMask st nu).1

theorem canonStOf_valid (r : RawState) : stValid (canonStOf r) := by
  unfold canonStOf
  set ax0' := rawAx0' r
  set nv := rawNv r
  set nu := rawNu r
  set xd0 := if r.ax1 - ax0' == 1 then 1 else 0
  set xd1 := if r.ax2 - r.ax1 == 1 then 1 else 0
  set yd0 := if r.ay1 - r.ay0 == 1 then 1 else 0
  set xl0' := if xd0 == 1 then 4 else r.xl0
  set xl1' := if xd0 == 1 && xd1 == 1 then 4 else r.xl1
  set yl0' := if yd0 == 1 then 4 else r.yl0
  set st0 := (4, 4, 4, 4, 0)
  have hv0 := stValid_init
  rcases hr1 : mapAssign st0 xl0' with ⟨st1, l0⟩
  have hv1 : stValid st1 := by have h := (mapAssign_spec st0 hv0 xl0').1; rw [hr1] at h; exact h
  rcases hr2 : mapAssign st1 xl1' with ⟨st2, l1⟩
  have hv2 : stValid st2 := by have h := (mapAssign_spec st1 hv1 xl1').1; rw [hr2] at h; exact h
  rcases hr3 : mapAssign st2 r.xl2 with ⟨st3, l2⟩
  have hv3 : stValid st3 := by have h := (mapAssign_spec st2 hv2 r.xl2).1; rw [hr3] at h; exact h
  rcases hr4 : mapAssign st3 r.xl3 with ⟨st4, l3⟩
  have hv4 : stValid st4 := by have h := (mapAssign_spec st3 hv3 r.xl3).1; rw [hr4] at h; exact h
  rcases hr5 : mapAssign st4 yl0' with ⟨st5, y0⟩
  have hv5 : stValid st5 := by have h := (mapAssign_spec st4 hv4 yl0').1; rw [hr5] at h; exact h
  rcases hr6 : mapAssign st5 r.yl1 with ⟨st6, y1⟩
  have hv6 : stValid st6 := by have h := (mapAssign_spec st5 hv5 r.yl1).1; rw [hr6] at h; exact h
  rcases hr7 : mapAssign st6 r.yl2 with ⟨st7, y2⟩
  have hv7 : stValid st7 := by have h := (mapAssign_spec st6 hv6 r.yl2).1; rw [hr7] at h; exact h
  rcases hr8 : mapMask st7 nv with ⟨st8, vm'⟩
  have hv8 : stValid st8 := by have h := (mapMask_spec st7 hv7 nv).1; rw [hr8] at h; exact h
  rcases hr9 : mapMask st8 nu with ⟨st9, um'⟩
  have hv9 : stValid st9 := by have h := (mapMask_spec st8 hv8 nu).1; rw [hr9] at h; exact h
  dsimp only; rw [hr1, hr2, hr3, hr4, hr5, hr6, hr7, hr8, hr9]; exact hv9

noncomputable def canonPermOf (r : RawState) : Equiv.Perm (Fin 4) :=
  stToPerm (canonStOf r) (canonStOf_valid r)

private lemma closeAndCanon_unfold (ax0 ax1 ax2 ax3 ax4 xl0 xl1 xl2 xl3 ay0 ay1 ay2 ay3 yl0 yl1 yl2 vm um : Nat) :
    let ax0' := if (ax0 == ax1) && (ax2 == ax1 + 1) then ax1 - 1 else ax0
    let rf := extBlocked3 ay0 ay1 ay2 ay3 yl0 yl1 yl2
    let cf := extBlocked4 ax0' ax1 ax2 ax3 ax4 xl0 xl1 xl2 xl3
    let nv := vm ||| rf
    let nu := if um != 0 then (um ||| cf ||| nv) else 0
    (((nv ||| nu ||| cf) &&& 15) == 15) = false →
    let xd0 := if ax1 - ax0' == 1 then 1 else 0
    let xd1 := if ax2 - ax1 == 1 then 1 else 0
    let xd2 := if ax3 - ax2 == 1 then 1 else 0
    let xd3 := if ax4 - ax3 == 1 then 1 else 0
    let yd0 := if ay1 - ay0 == 1 then 1 else 0
    let yd1 := if ay2 - ay1 == 1 then 1 else 0
    let yd2 := if ay3 - ay2 == 1 then 1 else 0
    let xl0' := if xd0 == 1 then 4 else xl0
    let xl1' := if xd0 == 1 && xd1 == 1 then 4 else xl1
    let yl0' := if yd0 == 1 then 4 else yl0
    ∀ st1 l0 st2 l1 st3 l2 st4 l3 st5 y0 st6 y1 st7 y2 st8 vm' st9 um',
      mapAssign (4, 4, 4, 4, 0) xl0' = (st1, l0) →
      mapAssign st1 xl1' = (st2, l1) →
      mapAssign st2 xl2 = (st3, l2) →
      mapAssign st3 xl3 = (st4, l3) →
      mapAssign st4 yl0' = (st5, y0) →
      mapAssign st5 yl1 = (st6, y1) →
      mapAssign st6 yl2 = (st7, y2) →
      mapMask st7 nv = (st8, vm') →
      mapMask st8 nu = (st9, um') →
      closeAndCanon ax0 ax1 ax2 ax3 ax4 xl0 xl1 xl2 xl3 ay0 ay1 ay2 ay3 yl0 yl1 yl2 vm um =
        packState xd0 xd1 xd2 xd3 l0 l1 l2 l3 yd0 yd1 yd2 y0 y1 y2 vm' um' := by
  intro ax0' rf cf nv nu hdead xd0 xd1 xd2 xd3 yd0 yd1 yd2 xl0' xl1' yl0'
    st1 l0 st2 l1 st3 l2 st4 l3 st5 y0 st6 y1 st7 y2 st8 vm' st9 um'
    h1 h2 h3 h4 h5 h6 h7 h8 h9
  unfold closeAndCanon
  dsimp only
  rw [ite_eq_right (by rw [hdead]; decide), h1, h2, h3, h4, h5, h6, h7, h8, h9]

private lemma closeAndCanon_eq_of_xl0_yl0
    (ax0 ax1 ax2 ax3 ax4 xl0a xl0b xl1 xl2 xl3 ay0 ay1 ay2 ay3 yl0a yl0b yl1 yl2 vm um : Nat) :
    let ax0' := if (ax0 == ax1) && (ax2 == ax1 + 1) then ax1 - 1 else ax0
    extBlocked4 ax0' ax1 ax2 ax3 ax4 xl0a xl1 xl2 xl3 =
      extBlocked4 ax0' ax1 ax2 ax3 ax4 xl0b xl1 xl2 xl3 →
    (if (if ax1 - ax0' == 1 then 1 else 0) == 1 then 4 else xl0a) =
      (if (if ax1 - ax0' == 1 then 1 else 0) == 1 then 4 else xl0b) →
    extBlocked3 ay0 ay1 ay2 ay3 yl0a yl1 yl2 =
      extBlocked3 ay0 ay1 ay2 ay3 yl0b yl1 yl2 →
    (if (if ay1 - ay0 == 1 then 1 else 0) == 1 then 4 else yl0a) =
      (if (if ay1 - ay0 == 1 then 1 else 0) == 1 then 4 else yl0b) →
    closeAndCanon ax0 ax1 ax2 ax3 ax4 xl0a xl1 xl2 xl3 ay0 ay1 ay2 ay3 yl0a yl1 yl2 vm um =
      closeAndCanon ax0 ax1 ax2 ax3 ax4 xl0b xl1 xl2 xl3 ay0 ay1 ay2 ay3 yl0b yl1 yl2 vm um := by
  intro ax0' hcf hx hrf hy
  unfold closeAndCanon
  dsimp only
  rw [hcf, hx, hrf, hy]

private lemma closeAndCanon_eq_of_xl01
    (ax0 ax1 ax2 ax3 ax4 xl0a xl0b xl1a xl1b xl2 xl3 ay0 ay1 ay2 ay3 yl0 yl1 yl2 vm um : Nat) :
    let ax0' := if (ax0 == ax1) && (ax2 == ax1 + 1) then ax1 - 1 else ax0
    extBlocked4 ax0' ax1 ax2 ax3 ax4 xl0a xl1a xl2 xl3 =
      extBlocked4 ax0' ax1 ax2 ax3 ax4 xl0b xl1b xl2 xl3 →
    (if (if ax1 - ax0' == 1 then 1 else 0) == 1 then 4 else xl0a) =
      (if (if ax1 - ax0' == 1 then 1 else 0) == 1 then 4 else xl0b) →
    (if ((if ax1 - ax0' == 1 then 1 else 0) == 1) && ((if ax2 - ax1 == 1 then 1 else 0) == 1) then 4 else xl1a) =
      (if ((if ax1 - ax0' == 1 then 1 else 0) == 1) && ((if ax2 - ax1 == 1 then 1 else 0) == 1) then 4 else xl1b) →
    closeAndCanon ax0 ax1 ax2 ax3 ax4 xl0a xl1a xl2 xl3 ay0 ay1 ay2 ay3 yl0 yl1 yl2 vm um =
      closeAndCanon ax0 ax1 ax2 ax3 ax4 xl0b xl1b xl2 xl3 ay0 ay1 ay2 ay3 yl0 yl1 yl2 vm um := by
  intro ax0' hcf hx0 hx1
  unfold closeAndCanon
  dsimp only
  rw [hcf, hx0, hx1]

private lemma stepStateDecoded_two (ds : DecodedState) (c : Nat) :
    stepStateDecoded ds 2 c =
      let forb := ds.veM ||| ds.ucf
      if ((forb >>> c) &&& 1) == 1 then (0, 0, 0)
      else
        let (_nx0, nx1, nx2, nx3, nx4) :=
          extendArm4 ds.ax0 ds.ax1 ds.ax2 ds.ax3 ds.ax4 ds.xl0 ds.xl1 ds.xl2 ds.xl3 c
        let (_ny0, ny1, ny2, ny3) := extendArm3 ds.ay0 ds.ay1 ds.ay2 ds.ay3 ds.yl0 ds.yl1 ds.yl2 c
        if (nx4 != 4) || (ny3 != 3) then (0, 0, 0)
        else
          let nc := closeAndCanon (nx1 - 1) (nx2 - 1) (nx3 - 1) (nx4 - 1) 4 ds.xl1 ds.xl2 ds.xl3 c
            (ny1 - 1) (ny2 - 1) (ny3 - 1) 3 ds.yl1 ds.yl2 c 0 0
          let l1 := (if ds.xl3 == c then 1 else 0) + (if ds.yl2 == c then 1 else 0)
          let l2 := (if ds.xl2 == c then 1 else 0) + (if ds.yl1 == c then 1 else 0)
          (nc, l1, l2) := rfl

theorem decode_rawCode (r : RawState) (hv : rawValid r) (halive : rawCode r ≠ 0) :
    let ds := decodeState (rawCode r)
    let π := canonPermOf r
    let ax0' := rawAx0' r
    let xd0 := if r.ax1 - ax0' == 1 then 1 else 0
    let xd1 := if r.ax2 - r.ax1 == 1 then 1 else 0
    let yd0 := if r.ay1 - r.ay0 == 1 then 1 else 0
    let xl0' := if xd0 == 1 then 4 else r.xl0
    let xl1' := if xd0 == 1 && xd1 == 1 then 4 else r.xl1
    let yl0' := if yd0 == 1 then 4 else r.yl0
    ds.ax0 = ax0' ∧ ds.ax1 = r.ax1 ∧ ds.ax2 = r.ax2 ∧ ds.ax3 = r.ax3 ∧ ds.ax4 = 4 ∧
    ds.xl0 = permLet π xl0' ∧ ds.xl1 = permLet π xl1' ∧ ds.xl2 = permLet π r.xl2 ∧ ds.xl3 = permLet π r.xl3 ∧
    ds.ay0 = r.ay0 ∧ ds.ay1 = r.ay1 ∧ ds.ay2 = r.ay2 ∧ ds.ay3 = 3 ∧
    ds.yl0 = permLet π yl0' ∧ ds.yl1 = permLet π r.yl1 ∧ ds.yl2 = permLet π r.yl2 ∧
    ds.um = permMask π (rawNu r) ∧
    ds.veM = permMask π (rawNv r) ∧
    ds.ucf = permMask π (rawNu r ||| rawCf r) := by
  dsimp only
  have hdead : (((rawNv r ||| rawNu r ||| rawCf r) &&& 15) == 15) = false := by
    by_contra h
    have ht : (((rawNv r ||| rawNu r ||| rawCf r) &&& 15) == 15) = true := by
      cases hx : (((rawNv r ||| rawNu r ||| rawCf r) &&& 15) == 15) <;> simp_all
    have hz : rawCode r = 0 := by
      unfold rawCode closeAndCanon
      change (if (((rawNv r ||| rawNu r ||| rawCf r) &&& 15) == 15) = true then 0 else _) = 0
      rw [ite_eq_left ht]
    exact halive hz
  set ax0' := rawAx0' r
  set nv := rawNv r
  set nu := rawNu r
  set xd0 := if r.ax1 - ax0' == 1 then 1 else 0
  set xd1 := if r.ax2 - r.ax1 == 1 then 1 else 0
  set xd2 := if r.ax3 - r.ax2 == 1 then 1 else 0
  set xd3 := if r.ax4 - r.ax3 == 1 then 1 else 0
  set yd0 := if r.ay1 - r.ay0 == 1 then 1 else 0
  set yd1 := if r.ay2 - r.ay1 == 1 then 1 else 0
  set yd2 := if r.ay3 - r.ay2 == 1 then 1 else 0
  set xl0' := if xd0 == 1 then 4 else r.xl0
  set xl1' := if xd0 == 1 && xd1 == 1 then 4 else r.xl1
  set yl0' := if yd0 == 1 then 4 else r.yl0
  set st0 := (4, 4, 4, 4, 0)
  rcases hr1 : mapAssign st0 xl0' with ⟨st1, l0⟩
  rcases hr2 : mapAssign st1 xl1' with ⟨st2, l1⟩
  rcases hr3 : mapAssign st2 r.xl2 with ⟨st3, l2⟩
  rcases hr4 : mapAssign st3 r.xl3 with ⟨st4, l3⟩
  rcases hr5 : mapAssign st4 yl0' with ⟨st5, y0⟩
  rcases hr6 : mapAssign st5 r.yl1 with ⟨st6, y1⟩
  rcases hr7 : mapAssign st6 r.yl2 with ⟨st7, y2⟩
  rcases hr8 : mapMask st7 nv with ⟨st8, vm'⟩
  rcases hr9 : mapMask st8 nu with ⟨st9, um'⟩
  set π := canonPermOf r
  have hv0 := stValid_init
  have hs1 := mapAssign_spec st0 hv0 xl0'; rw [hr1] at hs1; dsimp only at hs1; obtain ⟨hv1, hk1, _ha1, _hn1⟩ := hs1
  have hs2 := mapAssign_spec st1 hv1 xl1'; rw [hr2] at hs2; dsimp only at hs2; obtain ⟨hv2, hk2, _ha2, _hn2⟩ := hs2
  have hs3 := mapAssign_spec st2 hv2 r.xl2; rw [hr3] at hs3; dsimp only at hs3; obtain ⟨hv3, hk3, _ha3, _hn3⟩ := hs3
  have hs4 := mapAssign_spec st3 hv3 r.xl3; rw [hr4] at hs4; dsimp only at hs4; obtain ⟨hv4, hk4, _ha4, _hn4⟩ := hs4
  have hs5 := mapAssign_spec st4 hv4 yl0'; rw [hr5] at hs5; dsimp only at hs5; obtain ⟨hv5, hk5, _ha5, _hn5⟩ := hs5
  have hs6 := mapAssign_spec st5 hv5 r.yl1; rw [hr6] at hs6; dsimp only at hs6; obtain ⟨hv6, hk6, _ha6, _hn6⟩ := hs6
  have hs7 := mapAssign_spec st6 hv6 r.yl2; rw [hr7] at hs7; dsimp only at hs7; obtain ⟨hv7, hk7, _ha7, _hn7⟩ := hs7
  have hs8 := mapMask_spec st7 hv7 nv; rw [hr8] at hs8; dsimp only at hs8; obtain ⟨hv8, hk8, _, hm8⟩ := hs8
  have hs9 := mapMask_spec st8 hv8 nu; rw [hr9] at hs9; dsimp only at hs9; obtain ⟨_hv9, hk9, _, hm9⟩ := hs9
  have hst9 : canonStOf r = st9 := by
    unfold canonStOf; dsimp only; rw [hr1, hr2, hr3, hr4, hr5, hr6, hr7, hr8, hr9]
  have hπ_app : ∀ c : Fin 4, stGet st9 c < 4 → (π c).val = stGet st9 c := by
    intro c hc
    have hc' : stGet (canonStOf r) c < 4 := by rw [hst9]; exact hc
    have h := stToPerm_apply_of_assigned (canonStOf r) (canonStOf_valid r) c hc'
    exact h.trans (congrArg (fun s => stGet s c) hst9)
  have hlet : ∀ (s_in s_out : Nat × Nat × Nat × Nat × Nat) (ch out : Nat),
      mapAssign s_in ch = (s_out, out) →
      stValid s_in →
      (∀ c : Fin 4, stGet s_out c < 4 → stGet st9 c = stGet s_out c) →
      out = permLet π ch ∧ out < 5 := by
    intro s_in s_out ch out hma hvs hkeep
    have hsp := mapAssign_spec s_in hvs ch; rw [hma] at hsp; dsimp only at hsp
    obtain ⟨_, _, hlt, hge⟩ := hsp
    by_cases hc : ch < 4
    · obtain ⟨heq, hlt4⟩ := hlt hc
      have h9eq := hkeep ⟨ch, hc⟩ (by omega)
      have hp := hπ_app ⟨ch, hc⟩ (by omega)
      simp only [permLet, hc, ↓reduceDIte]
      exact ⟨by omega, by omega⟩
    · have h4 := (hge hc).2
      simp only [permLet, hc, ↓reduceDIte]
      exact ⟨h4, by omega⟩
  have hkeep8 : ∀ c : Fin 4, stGet st8 c < 4 → stGet st9 c = stGet st8 c := hk9
  have hkeep7 : ∀ c : Fin 4, stGet st7 c < 4 → stGet st9 c = stGet st7 c := fun c h => by
    rw [hkeep8 c (by rw [hk8 c h]; exact h), hk8 c h]
  have hkeep6 : ∀ c : Fin 4, stGet st6 c < 4 → stGet st9 c = stGet st6 c := fun c h => by
    rw [hkeep7 c (by rw [hk7 c h]; exact h), hk7 c h]
  have hkeep5 : ∀ c : Fin 4, stGet st5 c < 4 → stGet st9 c = stGet st5 c := fun c h => by
    rw [hkeep6 c (by rw [hk6 c h]; exact h), hk6 c h]
  have hkeep4 : ∀ c : Fin 4, stGet st4 c < 4 → stGet st9 c = stGet st4 c := fun c h => by
    rw [hkeep5 c (by rw [hk5 c h]; exact h), hk5 c h]
  have hkeep3 : ∀ c : Fin 4, stGet st3 c < 4 → stGet st9 c = stGet st3 c := fun c h => by
    rw [hkeep4 c (by rw [hk4 c h]; exact h), hk4 c h]
  have hkeep2 : ∀ c : Fin 4, stGet st2 c < 4 → stGet st9 c = stGet st2 c := fun c h => by
    rw [hkeep3 c (by rw [hk3 c h]; exact h), hk3 c h]
  have hkeep1 : ∀ c : Fin 4, stGet st1 c < 4 → stGet st9 c = stGet st1 c := fun c h => by
    rw [hkeep2 c (by rw [hk2 c h]; exact h), hk2 c h]
  obtain ⟨hl1, hlt1⟩ := hlet st0 st1 xl0' l0 hr1 hv0 hkeep1
  obtain ⟨hl2, hlt2⟩ := hlet st1 st2 xl1' l1 hr2 hv1 hkeep2
  obtain ⟨hl3, hlt3⟩ := hlet st2 st3 r.xl2 l2 hr3 hv2 hkeep3
  obtain ⟨hl4, hlt4⟩ := hlet st3 st4 r.xl3 l3 hr4 hv3 hkeep4
  obtain ⟨hl5, hlt5⟩ := hlet st4 st5 yl0' y0 hr5 hv4 hkeep5
  obtain ⟨hl6, hlt6⟩ := hlet st5 st6 r.yl1 y1 hr6 hv5 hkeep6
  obtain ⟨hl7, hlt7⟩ := hlet st6 st7 r.yl2 y2 hr7 hv6 hkeep7
  have hvm_eq : vm' = permMask π nv := hm8 π (fun c hc => by rw [hπ_app c (by rw [hk9 c hc]; exact hc), hk9 c hc])
  have hum_eq : um' = permMask π nu := hm9 π hπ_app
  have hcode_eq : rawCode r = packState xd0 xd1 xd2 xd3 l0 l1 l2 l3 yd0 yd1 yd2 y0 y1 y2 vm' um' :=
    closeAndCanon_unfold r.ax0 r.ax1 r.ax2 r.ax3 r.ax4 r.xl0 r.xl1 r.xl2 r.xl3
      r.ay0 r.ay1 r.ay2 r.ay3 r.yl0 r.yl1 r.yl2 r.vm r.um hdead
      st1 l0 st2 l1 st3 l2 st4 l3 st5 y0 st6 y1 st7 y2 st8 vm' st9 um'
      hr1 hr2 hr3 hr4 hr5 hr6 hr7 hr8 hr9
  rw [hcode_eq]
  have hxd0 : xd0 < 2 := by dsimp only [xd0]; split_ifs <;> omega
  have hxd1 : xd1 < 2 := by dsimp only [xd1]; split_ifs <;> omega
  have hxd2 : xd2 < 2 := by dsimp only [xd2]; split_ifs <;> omega
  have hxd3 : xd3 < 2 := by dsimp only [xd3]; split_ifs <;> omega
  have hyd0 : yd0 < 2 := by dsimp only [yd0]; split_ifs <;> omega
  have hyd1 : yd1 < 2 := by dsimp only [yd1]; split_ifs <;> omega
  have hyd2 : yd2 < 2 := by dsimp only [yd2]; split_ifs <;> omega
  have hdec := decodeState_packState xd0 xd1 xd2 xd3 l0 l1 l2 l3 yd0 yd1 yd2 y0 y1 y2 vm' um'
    hxd0 hxd1 hxd2 hxd3 hlt1 hlt2 hlt3 hlt4 hyd0 hyd1 hyd2 hlt5 hlt6 hlt7
    (by rw [hvm_eq]; exact permMask_lt16 π nv) (by rw [hum_eq]; exact permMask_lt16 π nu)
  rcases hv with ⟨hax4, hax3a, hax3b, hax2a, hax2b, hax1a, hax1b, hax0a, hax0b,
    hay3, hay2a, hay2b, hay1a, hay1b, hay0a, hay0b, _⟩
  have hax0'_bd : ax0' ≤ r.ax1 ∧ r.ax1 ≤ ax0' + 1 := by
    dsimp only [ax0', rawAx0']; split_ifs with h
    · simp only [Bool.and_eq_true, beq_iff_eq] at h; omega
    · omega
  have hax3_eq : 4 - xd3 = r.ax3 := by
    dsimp only [xd3]; by_cases h : r.ax4 - r.ax3 = 1 <;> simp [h] <;> omega
  have hax2_eq : 4 - xd3 - xd2 = r.ax2 := by
    rw [hax3_eq]; dsimp only [xd2]; by_cases h : r.ax3 - r.ax2 = 1 <;> simp [h] <;> omega
  have hax1_eq : 4 - xd3 - xd2 - xd1 = r.ax1 := by
    rw [hax2_eq]; dsimp only [xd1]; by_cases h : r.ax2 - r.ax1 = 1 <;> simp [h] <;> omega
  have hax0_eq : 4 - xd3 - xd2 - xd1 - xd0 = ax0' := by
    rw [hax1_eq]; dsimp only [xd0]; by_cases h : r.ax1 - ax0' = 1 <;> simp [h] <;> omega
  have hay2_eq : 3 - yd2 = r.ay2 := by
    dsimp only [yd2]; by_cases h : r.ay3 - r.ay2 = 1 <;> simp [h] <;> omega
  have hay1_eq : 3 - yd2 - yd1 = r.ay1 := by
    rw [hay2_eq]; dsimp only [yd1]; by_cases h : r.ay2 - r.ay1 = 1 <;> simp [h] <;> omega
  have hay0_eq : 3 - yd2 - yd1 - yd0 = r.ay0 := by
    rw [hay1_eq]; dsimp only [yd0]; by_cases h : r.ay1 - r.ay0 = 1 <;> simp [h] <;> omega
  rcases hdec with ⟨d4, d3, d2, d1, d0, dl0, dl1, dl2, dl3, dy3, dy2, dy1, dy0, dyl0, dyl1, dyl2, dum, dveM, ducf⟩
  rw [hax3_eq] at d3; rw [hax2_eq] at d2; rw [hax1_eq] at d1; rw [hax0_eq] at d0
  rw [hay2_eq] at dy2; rw [hay1_eq] at dy1; rw [hay0_eq] at dy0
  have dl0' := dl0.trans hl1
  have dl1' := dl1.trans hl2
  have dl2' := dl2.trans hl3
  have dl3' := dl3.trans hl4
  have dyl0' := dyl0.trans hl5
  have dyl1' := dyl1.trans hl6
  have dyl2' := dyl2.trans hl7
  have dum' := dum.trans hum_eq
  have hveM_simp : (permMask π nv ||| extBlocked3 r.ay0 r.ay1 r.ay2 3 (permLet π yl0') (permLet π r.yl1) (permLet π r.yl2)) =
      permMask π nv := by
    rw [extBlocked3_perm, ← permMask_or]
    have her := extBlocked3_erase r.ay0 r.ay1 r.ay2 3 r.yl0 r.yl1 r.yl2 hay0a
    dsimp only at her
    rw [her]
    have hrf : extBlocked3 r.ay0 r.ay1 r.ay2 3 r.yl0 r.yl1 r.yl2 = rawRf r := by
      unfold rawRf; rw [hay3]
    rw [hrf]
    congr 1; unfold nv rawNv
    apply Nat.eq_of_testBit_eq; intro k; simp [Nat.testBit_or]
  have hucf_simp : (permMask π nu ||| extBlocked4 ax0' r.ax1 r.ax2 r.ax3 4 (permLet π xl0') (permLet π xl1') (permLet π r.xl2) (permLet π r.xl3)) =
      permMask π (nu ||| rawCf r) := by
    rw [extBlocked4_perm, ← permMask_or]
    have her := extBlocked4_erase ax0' r.ax1 r.ax2 r.ax3 4 r.xl0 r.xl1 r.xl2 r.xl3 hax0'_bd.1 hax1a
    rw [her]
    congr 2; unfold rawCf; rw [hax4]
  have dveM' : (decodeState (packState xd0 xd1 xd2 xd3 l0 l1 l2 l3 yd0 yd1 yd2 y0 y1 y2 vm' um')).veM = permMask π nv := by
    refine dveM.trans ?_
    rw [dy0, dy1, dy2, dy3, hl5, hl6, hl7, hvm_eq]
    exact hveM_simp
  have ducf' : (decodeState (packState xd0 xd1 xd2 xd3 l0 l1 l2 l3 yd0 yd1 yd2 y0 y1 y2 vm' um')).ucf = permMask π (nu ||| rawCf r) := by
    refine ducf.trans ?_
    rw [d0, d1, d2, d3, d4, hl1, hl2, hl3, hl4, hum_eq]
    exact hucf_simp
  exact ⟨d0, d1, d2, d3, d4, dl0', dl1', dl2', dl3', dy0, dy1, dy2, dy3, dyl0', dyl1', dyl2', dum', dveM', ducf'⟩

def rawStep (r : RawState) (mtype c : Nat) : RawState :=
  let ax0' := rawAx0' r
  let nv := rawNv r
  let nu := rawNu r
  let cf := rawCf r
  match mtype with
  | 0 =>
    let (ny0, ny1, ny2, ny3) := extendArm3 r.ay0 r.ay1 r.ay2 r.ay3 r.yl0 r.yl1 r.yl2 c
    { ax0 := r.ax1, ax1 := r.ax2, ax2 := r.ax3, ax3 := r.ax4, ax4 := 4,
      xl0 := r.xl1, xl1 := r.xl2, xl2 := r.xl3, xl3 := c,
      ay0 := ny0, ay1 := ny1, ay2 := ny2, ay3 := ny3,
      yl0 := r.yl0, yl1 := r.yl1, yl2 := r.yl2,
      vm := nv, um := nu ||| cf ||| (1 <<< c) }
  | 1 =>
    let (nx0, nx1, nx2, nx3, nx4) :=
      extendArm4 ax0' r.ax1 r.ax2 r.ax3 r.ax4 r.xl0 r.xl1 r.xl2 r.xl3 c
    { ax0 := nx0, ax1 := nx1, ax2 := nx2, ax3 := nx3, ax4 := nx4,
      xl0 := r.xl0, xl1 := r.xl1, xl2 := r.xl2, xl3 := r.xl3,
      ay0 := r.ay1, ay1 := r.ay2, ay2 := r.ay3, ay3 := 3,
      yl0 := r.yl1, yl1 := r.yl2, yl2 := c,
      vm := nv ||| (1 <<< c), um := 0 }
  | _ =>
    let (_nx0, nx1, nx2, nx3, nx4) :=
      extendArm4 ax0' r.ax1 r.ax2 r.ax3 r.ax4 r.xl0 r.xl1 r.xl2 r.xl3 c
    let (_ny0, ny1, ny2, ny3) := extendArm3 r.ay0 r.ay1 r.ay2 r.ay3 r.yl0 r.yl1 r.yl2 c
    { ax0 := nx1 - 1, ax1 := nx2 - 1, ax2 := nx3 - 1, ax3 := nx4 - 1, ax4 := 4,
      xl0 := r.xl1, xl1 := r.xl2, xl2 := r.xl3, xl3 := c,
      ay0 := ny1 - 1, ay1 := ny2 - 1, ay2 := ny3 - 1, ay3 := 3,
      yl0 := r.yl1, yl1 := r.yl2, yl2 := c,
      vm := 0, um := 0 }

private lemma rawStep_zero (r : RawState) (c : Nat) :
    rawStep r 0 c =
      let (ny0, ny1, ny2, ny3) := extendArm3 r.ay0 r.ay1 r.ay2 r.ay3 r.yl0 r.yl1 r.yl2 c
      { ax0 := r.ax1, ax1 := r.ax2, ax2 := r.ax3, ax3 := r.ax4, ax4 := 4,
        xl0 := r.xl1, xl1 := r.xl2, xl2 := r.xl3, xl3 := c,
        ay0 := ny0, ay1 := ny1, ay2 := ny2, ay3 := ny3,
        yl0 := r.yl0, yl1 := r.yl1, yl2 := r.yl2,
        vm := rawNv r, um := rawNu r ||| rawCf r ||| (1 <<< c) } := rfl

private lemma rawStep_one (r : RawState) (c : Nat) :
    rawStep r 1 c =
      let ax0' := rawAx0' r
      let (nx0, nx1, nx2, nx3, nx4) :=
        extendArm4 ax0' r.ax1 r.ax2 r.ax3 r.ax4 r.xl0 r.xl1 r.xl2 r.xl3 c
      { ax0 := nx0, ax1 := nx1, ax2 := nx2, ax3 := nx3, ax4 := nx4,
        xl0 := r.xl0, xl1 := r.xl1, xl2 := r.xl2, xl3 := r.xl3,
        ay0 := r.ay1, ay1 := r.ay2, ay2 := r.ay3, ay3 := 3,
        yl0 := r.yl1, yl1 := r.yl2, yl2 := c,
        vm := rawNv r ||| (1 <<< c), um := 0 } := rfl

private lemma rawStep_two (r : RawState) (c : Nat) :
    rawStep r 2 c =
      let ax0' := rawAx0' r
      let (_nx0, nx1, nx2, nx3, nx4) :=
        extendArm4 ax0' r.ax1 r.ax2 r.ax3 r.ax4 r.xl0 r.xl1 r.xl2 r.xl3 c
      let (_ny0, ny1, ny2, ny3) := extendArm3 r.ay0 r.ay1 r.ay2 r.ay3 r.yl0 r.yl1 r.yl2 c
      { ax0 := nx1 - 1, ax1 := nx2 - 1, ax2 := nx3 - 1, ax3 := nx4 - 1, ax4 := 4,
        xl0 := r.xl1, xl1 := r.xl2, xl2 := r.xl3, xl3 := c,
        ay0 := ny1 - 1, ay1 := ny2 - 1, ay2 := ny3 - 1, ay3 := 3,
        yl0 := r.yl1, yl1 := r.yl2, yl2 := c,
        vm := 0, um := 0 } := rfl

private lemma rawMasks_lt16 (r : RawState) (hv : rawValid r) :
    rawRf r < 16 ∧ rawCf r < 16 ∧ rawNv r < 16 ∧ rawNu r < 16 := by
  have hrf : rawRf r < 16 := by unfold rawRf extBlocked3; split_ifs <;> decide
  have hcf : rawCf r < 16 := by unfold rawCf extBlocked4; split_ifs <;> decide
  have hvm : r.vm < 16 := hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hum : r.um < 16 := hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hnv : rawNv r < 16 := Nat.or_lt_two_pow (n := 4) hvm hrf
  have hnu : rawNu r < 16 := by
    unfold rawNu; split_ifs
    · exact Nat.or_lt_two_pow (n := 4) (Nat.or_lt_two_pow (n := 4) hum hcf) hnv
    · decide
  exact ⟨hrf, hcf, hnv, hnu⟩

theorem stepState_rawCode (r : RawState) (hv : rawValid r) (halive : rawCode r ≠ 0)
    (mtype : Fin 3) (c : Fin 4) :
    let π := canonPermOf r
    let ec := (π c).val
    (mtype.val = 0 → ((rawNv r >>> c.val) &&& 1) = 0 →
      (extendArm3 r.ay0 r.ay1 r.ay2 r.ay3 r.yl0 r.yl1 r.yl2 c.val).2.2.2 = 3 →
      stepState (rawCode r) 0 ec =
        (rawCode (rawStep r 0 c.val), if r.xl3 == c.val then 1 else 0, if r.xl2 == c.val then 1 else 0)) ∧
    (mtype.val = 1 → r.um = 0 →
      (extendArm4 (rawAx0' r) r.ax1 r.ax2 r.ax3 r.ax4 r.xl0 r.xl1 r.xl2 r.xl3 c.val).2.2.2.2 = 4 →
      (extendArm4 (rawAx0' r) r.ax1 r.ax2 r.ax3 r.ax4 r.xl0 r.xl1 r.xl2 r.xl3 c.val).2.2.2.1 < 4 →
      stepState (rawCode r) 1 ec =
        (rawCode (rawStep r 1 c.val), if r.yl2 == c.val then 1 else 0, if r.yl1 == c.val then 1 else 0)) ∧
    (mtype.val = 2 → (((rawNv r ||| rawNu r ||| rawCf r) >>> c.val) &&& 1) = 0 →
      (extendArm4 (rawAx0' r) r.ax1 r.ax2 r.ax3 r.ax4 r.xl0 r.xl1 r.xl2 r.xl3 c.val).2.2.2.2 = 4 →
      (extendArm3 r.ay0 r.ay1 r.ay2 r.ay3 r.yl0 r.yl1 r.yl2 c.val).2.2.2 = 3 →
      stepState (rawCode r) 2 ec =
        (rawCode (rawStep r 2 c.val),
          (if r.xl3 == c.val then 1 else 0) + (if r.yl2 == c.val then 1 else 0),
          (if r.xl2 == c.val then 1 else 0) + (if r.yl1 == c.val then 1 else 0))) := by
  set π := canonPermOf r
  have hdec := decode_rawCode r hv halive
  rcases hdec with ⟨d0, d1, d2, d3, d4, dl0, dl1, dl2, dl3, dy0, dy1, dy2, dy3, dyl0, dyl1, dyl2, dum, dveM, ducf⟩
  obtain ⟨hrf, hcf, hnv, hnu⟩ := rawMasks_lt16 r hv
  rcases hv with ⟨hax4, hax3a, hax3b, hax2a, hax2b, hax1a, hax1b, hax0a, hax0b,
    hay3, hay2a, hay2b, hay1a, hay1b, hay0a, hay0b, hxl0, hxl1, hxl2, hxl3, hyl0, hyl1, hyl2, hvm, hum⟩
  have hax0'_bd : rawAx0' r ≤ r.ax1 ∧ r.ax1 ≤ rawAx0' r + 1 := by
    unfold rawAx0'; split_ifs with h
    · simp only [Bool.and_eq_true, beq_iff_eq] at h; omega
    · omega
  have hpc : (π c).val = permLet π c.val := by simp [permLet, c.isLt]
  have hshift_c : (1 <<< (π c).val) = permMask π (1 <<< c.val) := (permMask_singleton π c).symm
  have h1c_lt : (1 <<< c.val) < 16 := by
    have := c.isLt; generalize c.val = k at *; interval_cases k <;> decide
  have hext3 : extendArm3 r.ay0 r.ay1 r.ay2 3
      (permLet π (if (if r.ay1 - r.ay0 == 1 then 1 else 0) == 1 then 4 else r.yl0))
      (permLet π r.yl1) (permLet π r.yl2) (π c).val =
      extendArm3 r.ay0 r.ay1 r.ay2 r.ay3 r.yl0 r.yl1 r.yl2 c.val := by
    rw [hpc, extendArm3_perm π _ _ _ _ _ _ _ c.isLt, hay3]
    by_cases h : r.ay1 - r.ay0 = 1
    · have ha1 : r.ay1 = r.ay0 + 1 := by omega
      simp only [h, beq_self_eq_true, ↓reduceIte]
      exact extendArm3_erase0 r.ay0 r.ay1 r.ay2 3 r.yl0 4 r.yl1 r.yl2 c.val ha1
    · simp [h]
  have hext4 : extendArm4 (rawAx0' r) r.ax1 r.ax2 r.ax3 4
      (permLet π (if (if r.ax1 - rawAx0' r == 1 then 1 else 0) == 1 then 4 else r.xl0))
      (permLet π (if ((if r.ax1 - rawAx0' r == 1 then 1 else 0) == 1) && ((if r.ax2 - r.ax1 == 1 then 1 else 0) == 1) then 4 else r.xl1))
      (permLet π r.xl2) (permLet π r.xl3) (π c).val =
      extendArm4 (rawAx0' r) r.ax1 r.ax2 r.ax3 r.ax4 r.xl0 r.xl1 r.xl2 r.xl3 c.val := by
    rw [hpc, extendArm4_perm π _ _ _ _ _ _ _ _ _ c.isLt, hax4]
    by_cases h1 : r.ax1 - rawAx0' r = 1
    · have ha1 : r.ax1 = rawAx0' r + 1 := by omega
      by_cases h2 : r.ax2 - r.ax1 = 1
      · have ha2 : r.ax2 = r.ax1 + 1 := by omega
        simp only [h1, h2, beq_self_eq_true, Bool.and_self, ↓reduceIte]
        rw [extendArm4_erase0 (rawAx0' r) r.ax1 r.ax2 r.ax3 4 r.xl0 4 4 r.xl2 r.xl3 c.val ha1,
            extendArm4_erase1 (rawAx0' r) r.ax1 r.ax2 r.ax3 4 r.xl0 r.xl1 4 r.xl2 r.xl3 c.val ha1 ha2]
      · simp only [h1, beq_self_eq_true, ↓reduceIte]
        have hf : ((if r.ax2 - r.ax1 == 1 then 1 else 0) == 1) = false := by simp [h2]
        simp only [hf, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        exact extendArm4_erase0 (rawAx0' r) r.ax1 r.ax2 r.ax3 4 r.xl0 4 r.xl1 r.xl2 r.xl3 c.val ha1
    · have hf : ((if r.ax1 - rawAx0' r == 1 then 1 else 0) == 1) = false := by simp [h1]
      simp only [hf, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  have h1 := permLet_eq_iff π c.isLt (a := r.xl3)
  have h2 := permLet_eq_iff π c.isLt (a := r.xl2)
  have h3 := permLet_eq_iff π c.isLt (a := r.yl2)
  have h4 := permLet_eq_iff π c.isLt (a := r.yl1)
  refine ⟨?_, ?_, ?_⟩
  ·
    intro _ hbit hny3
    unfold stepState stepStateDecoded
    dsimp only
    rw [d1, d2, d3, d4, dl1, dl2, dl3, dy0, dy1, dy2, dy3, dyl0, dyl1, dyl2, dveM, ducf]
    rw [permMask_bit, hbit]
    simp only [show (0 == 1) = false from rfl, Bool.false_eq_true, ↓reduceIte]
    rw [hext3]
    rcases hny : extendArm3 r.ay0 r.ay1 r.ay2 r.ay3 r.yl0 r.yl1 r.yl2 c.val with ⟨ny0, ny1, ny2, ny3⟩
    rw [hny] at hny3; dsimp only at hny3
    simp only [hny3, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    rw [hshift_c, hpc, h1, h2, ← permMask_or]
    have hlt_um : (rawNu r ||| rawCf r ||| (1 <<< c.val)) < 16 :=
      Nat.or_lt_two_pow (n := 4) (Nat.or_lt_two_pow (n := 4) hnu hcf) h1c_lt
    have hcl := closeAndCanon_perm_inv π r.ax1 r.ax2 r.ax3 4 4
      (if ((if r.ax1 - rawAx0' r == 1 then 1 else 0) == 1) && ((if r.ax2 - r.ax1 == 1 then 1 else 0) == 1) then 4 else r.xl1)
      r.xl2 r.xl3 c.val ny0 ny1 ny2 3
      (if (if r.ay1 - r.ay0 == 1 then 1 else 0) == 1 then 4 else r.yl0)
      r.yl1 r.yl2 (rawNv r) (rawNu r ||| rawCf r ||| (1 <<< c.val)) hnv hlt_um
    rw [hcl]
    have hraw_eq :
        closeAndCanon r.ax1 r.ax2 r.ax3 4 4
          (if ((if r.ax1 - rawAx0' r == 1 then 1 else 0) == 1) && ((if r.ax2 - r.ax1 == 1 then 1 else 0) == 1) then 4 else r.xl1)
          r.xl2 r.xl3 c.val ny0 ny1 ny2 3
          (if (if r.ay1 - r.ay0 == 1 then 1 else 0) == 1 then 4 else r.yl0)
          r.yl1 r.yl2 (rawNv r) (rawNu r ||| rawCf r ||| (1 <<< c.val)) =
        rawCode (rawStep r 0 c.val) := by
      have hrhs : rawCode (rawStep r 0 c.val) =
          closeAndCanon r.ax1 r.ax2 r.ax3 4 4 r.xl1 r.xl2 r.xl3 c.val ny0 ny1 ny2 3
            r.yl0 r.yl1 r.yl2 (rawNv r) (rawNu r ||| rawCf r ||| (1 <<< c.val)) := by
        unfold rawCode rawStep
        dsimp only
        rw [hny, hax4, hny3]
        rfl
      rw [hrhs]
      have hxl1_same :
          ∀ (l0a l0b : Nat),
            (((if (r.ax1 == r.ax2) && (r.ax3 == r.ax2 + 1) then r.ax2 - 1 else r.ax1) + 1 = r.ax2) →
             (extBlocked4 (if (r.ax1 == r.ax2) && (r.ax3 == r.ax2 + 1) then r.ax2 - 1 else r.ax1) r.ax2 r.ax3 4 4 l0a r.xl2 r.xl3 c.val =
              extBlocked4 (if (r.ax1 == r.ax2) && (r.ax3 == r.ax2 + 1) then r.ax2 - 1 else r.ax1) r.ax2 r.ax3 4 4 l0b r.xl2 r.xl3 c.val) ∧
             (if (if r.ax2 - (if (r.ax1 == r.ax2) && (r.ax3 == r.ax2 + 1) then r.ax2 - 1 else r.ax1) == 1 then 1 else 0) == 1 then 4 else l0a) =
             (if (if r.ax2 - (if (r.ax1 == r.ax2) && (r.ax3 == r.ax2 + 1) then r.ax2 - 1 else r.ax1) == 1 then 1 else 0) == 1 then 4 else l0b)) := by
        intro l0a l0b hstep1
        refine ⟨?_, ?_⟩
        · unfold extBlocked4
          have : ∀ k, extendArm4 (if (r.ax1 == r.ax2) && (r.ax3 == r.ax2 + 1) then r.ax2 - 1 else r.ax1) r.ax2 r.ax3 4 4 l0a r.xl2 r.xl3 c.val k =
              extendArm4 (if (r.ax1 == r.ax2) && (r.ax3 == r.ax2 + 1) then r.ax2 - 1 else r.ax1) r.ax2 r.ax3 4 4 l0b r.xl2 r.xl3 c.val k :=
            fun k => extendArm4_erase0 _ _ _ _ _ l0b l0a _ _ _ k hstep1.symm
          simp only [this]
        · have hsub1 : r.ax2 - (if (r.ax1 == r.ax2) && (r.ax3 == r.ax2 + 1) then r.ax2 - 1 else r.ax1) = 1 := by omega
          rw [hsub1]; simp
      have hyl0_same :
          ∀ (l0a l0b : Nat), (ny0 + 1 = ny1) →
            (extBlocked3 ny0 ny1 ny2 3 l0a r.yl1 r.yl2 = extBlocked3 ny0 ny1 ny2 3 l0b r.yl1 r.yl2) ∧
            (if (if ny1 - ny0 == 1 then 1 else 0) == 1 then 4 else l0a) =
            (if (if ny1 - ny0 == 1 then 1 else 0) == 1 then 4 else l0b) := by
        intro l0a l0b hstep1
        refine ⟨?_, ?_⟩
        · unfold extBlocked3
          have : ∀ k, extendArm3 ny0 ny1 ny2 3 l0a r.yl1 r.yl2 k = extendArm3 ny0 ny1 ny2 3 l0b r.yl1 r.yl2 k :=
            fun k => extendArm3_erase0 _ _ _ _ l0b l0a _ _ k hstep1.symm
          simp only [this]
        · have hsub1 : ny1 - ny0 = 1 := by omega
          simp [hsub1]
      have hxl1_c :
          extBlocked4 (if (r.ax1 == r.ax2) && (r.ax3 == r.ax2 + 1) then r.ax2 - 1 else r.ax1) r.ax2 r.ax3 4 4
            (if ((if r.ax1 - rawAx0' r == 1 then 1 else 0) == 1) && ((if r.ax2 - r.ax1 == 1 then 1 else 0) == 1) then 4 else r.xl1)
            r.xl2 r.xl3 c.val =
          extBlocked4 (if (r.ax1 == r.ax2) && (r.ax3 == r.ax2 + 1) then r.ax2 - 1 else r.ax1) r.ax2 r.ax3 4 4 r.xl1 r.xl2 r.xl3 c.val ∧
          (if (if r.ax2 - (if (r.ax1 == r.ax2) && (r.ax3 == r.ax2 + 1) then r.ax2 - 1 else r.ax1) == 1 then 1 else 0) == 1 then 4 else
            (if ((if r.ax1 - rawAx0' r == 1 then 1 else 0) == 1) && ((if r.ax2 - r.ax1 == 1 then 1 else 0) == 1) then 4 else r.xl1)) =
          (if (if r.ax2 - (if (r.ax1 == r.ax2) && (r.ax3 == r.ax2 + 1) then r.ax2 - 1 else r.ax1) == 1 then 1 else 0) == 1 then 4 else r.xl1) := by
        by_cases hx : (((if r.ax1 - rawAx0' r == 1 then 1 else 0) == 1) && ((if r.ax2 - r.ax1 == 1 then 1 else 0) == 1)) = true
        · rw [ite_eq_left hx]
          simp only [Bool.and_eq_true, beq_iff_eq] at hx
          have h21 : r.ax2 - r.ax1 = 1 := by by_contra hne; simp [hne] at hx
          have hstep1 : (if (r.ax1 == r.ax2) && (r.ax3 == r.ax2 + 1) then r.ax2 - 1 else r.ax1) + 1 = r.ax2 := by
            split_ifs with h <;> simp_all; omega
          exact hxl1_same 4 r.xl1 hstep1
        · rw [ite_eq_right hx]; exact ⟨rfl, rfl⟩
      have hyl0_c :
          extBlocked3 ny0 ny1 ny2 3 (if (if r.ay1 - r.ay0 == 1 then 1 else 0) == 1 then 4 else r.yl0) r.yl1 r.yl2 =
            extBlocked3 ny0 ny1 ny2 3 r.yl0 r.yl1 r.yl2 ∧
          (if (if ny1 - ny0 == 1 then 1 else 0) == 1 then 4 else
            (if (if r.ay1 - r.ay0 == 1 then 1 else 0) == 1 then 4 else r.yl0)) =
          (if (if ny1 - ny0 == 1 then 1 else 0) == 1 then 4 else r.yl0) := by
        by_cases hy : ((if r.ay1 - r.ay0 == 1 then 1 else 0) == 1) = true
        · rw [ite_eq_left hy]
          simp only [beq_iff_eq] at hy
          have h10 : r.ay1 - r.ay0 = 1 := by by_contra hne; simp [hne] at hy
          have hny01 : ny0 + 1 = ny1 := by
            unfold extendArm3 at hny; simp only [Prod.mk.injEq, Nat.max_def] at hny
            rcases hny with ⟨rfl, rfl, _, _⟩
            split_ifs <;> omega
          exact hyl0_same 4 r.yl0 hny01
        · rw [ite_eq_right hy]; exact ⟨rfl, rfl⟩
      exact closeAndCanon_eq_of_xl0_yl0 r.ax1 r.ax2 r.ax3 4 4 _ r.xl1 r.xl2 r.xl3 c.val
        ny0 ny1 ny2 3 _ r.yl0 r.yl1 r.yl2 (rawNv r) (rawNu r ||| rawCf r ||| (1 <<< c.val))
        hxl1_c.1 hxl1_c.2 hyl0_c.1 hyl0_c.2
    rw [hraw_eq]
  ·
    intro _ hum0 hnx4 hnx3
    unfold stepState stepStateDecoded
    dsimp only
    rw [d0, d1, d2, d3, d4, dl0, dl1, dl2, dl3, dy1, dy2, dy3, dyl1, dyl2, dum, dveM]
    have hnu0 : rawNu r = 0 := by unfold rawNu; simp [hum0]
    rw [hnu0, permMask_zero]
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    rw [hext4]
    rcases hnx : extendArm4 (rawAx0' r) r.ax1 r.ax2 r.ax3 r.ax4 r.xl0 r.xl1 r.xl2 r.xl3 c.val with ⟨nx0, nx1, nx2, nx3, nx4⟩
    rw [hnx] at hnx4 hnx3; dsimp only at hnx4 hnx3
    have hcond : ((nx4 != 4) || decide (4 ≤ nx3)) = false := by simp; omega
    simp only [hcond, Bool.false_eq_true, ↓reduceIte]
    rw [hshift_c, hpc, h3, h4, ← permMask_or]
    have hlt_vm : (rawNv r ||| (1 <<< c.val)) < 16 := Nat.or_lt_two_pow (n := 4) hnv h1c_lt
    have hcl := closeAndCanon_perm_inv π nx0 nx1 nx2 nx3 nx4
      (if (if r.ax1 - rawAx0' r == 1 then 1 else 0) == 1 then 4 else r.xl0)
      (if ((if r.ax1 - rawAx0' r == 1 then 1 else 0) == 1) && ((if r.ax2 - r.ax1 == 1 then 1 else 0) == 1) then 4 else r.xl1)
      r.xl2 r.xl3 r.ay1 r.ay2 3 3 r.yl1 r.yl2 c.val (rawNv r ||| (1 <<< c.val)) 0 hlt_vm (by decide)
    rw [permMask_zero] at hcl
    rw [hcl]
    have hraw_eq :
        closeAndCanon nx0 nx1 nx2 nx3 nx4
          (if (if r.ax1 - rawAx0' r == 1 then 1 else 0) == 1 then 4 else r.xl0)
          (if ((if r.ax1 - rawAx0' r == 1 then 1 else 0) == 1) && ((if r.ax2 - r.ax1 == 1 then 1 else 0) == 1) then 4 else r.xl1)
          r.xl2 r.xl3 r.ay1 r.ay2 3 3 r.yl1 r.yl2 c.val (rawNv r ||| (1 <<< c.val)) 0 =
        rawCode (rawStep r 1 c.val) := by
      have hrhs : rawCode (rawStep r 1 c.val) =
          closeAndCanon nx0 nx1 nx2 nx3 nx4 r.xl0 r.xl1 r.xl2 r.xl3 r.ay1 r.ay2 3 3 r.yl1 r.yl2 c.val (rawNv r ||| (1 <<< c.val)) 0 := by
        unfold rawCode rawStep; dsimp only; rw [hnx, hay3]; rfl
      rw [hrhs]
      by_cases h10 : r.ax1 - rawAx0' r = 1
      · have hnx01 : nx0 + 1 = nx1 := by
          unfold extendArm4 Nat.max at hnx; simp only [Prod.mk.injEq] at hnx
          rcases hnx with ⟨rfl, rfl, _, _, _⟩; split_ifs <;> omega
        have hnx0'_eq : (if (nx0 == nx1) && (nx2 == nx1 + 1) then nx1 - 1 else nx0) = nx0 := by
          have : (nx0 == nx1) = false := by simp; omega
          simp [this]
        have hsub01 : nx1 - nx0 = 1 := by omega
        by_cases h21 : r.ax2 - r.ax1 = 1
        · have hnx12 : nx1 + 1 = nx2 := by
            unfold extendArm4 Nat.max at hnx; simp only [Prod.mk.injEq] at hnx
            rcases hnx with ⟨rfl, rfl, rfl, _, _⟩; split_ifs <;> omega
          have hsub12 : nx2 - nx1 = 1 := by omega
          simp only [h10, h21, beq_self_eq_true, Bool.and_self, ↓reduceIte]
          apply closeAndCanon_eq_of_xl01
          · rw [hnx0'_eq]
            unfold extBlocked4
            have : ∀ k, extendArm4 nx0 nx1 nx2 nx3 nx4 4 4 r.xl2 r.xl3 k = extendArm4 nx0 nx1 nx2 nx3 nx4 r.xl0 r.xl1 r.xl2 r.xl3 k :=
              fun k => by rw [extendArm4_erase0 nx0 nx1 nx2 nx3 nx4 r.xl0 4 4 r.xl2 r.xl3 k hnx01.symm,
                              extendArm4_erase1 nx0 nx1 nx2 nx3 nx4 r.xl0 r.xl1 4 r.xl2 r.xl3 k hnx01.symm hnx12.symm]
            simp only [this]
          · rw [hnx0'_eq, hsub01]; simp
          · rw [hnx0'_eq, hsub01, hsub12]; simp
        · have hf2 : ((if r.ax2 - r.ax1 == 1 then 1 else 0) == 1) = false := by simp [h21]
          simp only [h10, beq_self_eq_true, ↓reduceIte, hf2, Bool.and_false, Bool.false_eq_true]
          apply closeAndCanon_eq_of_xl01
          · rw [hnx0'_eq]
            unfold extBlocked4
            have : ∀ k, extendArm4 nx0 nx1 nx2 nx3 nx4 4 r.xl1 r.xl2 r.xl3 k = extendArm4 nx0 nx1 nx2 nx3 nx4 r.xl0 r.xl1 r.xl2 r.xl3 k :=
              fun k => extendArm4_erase0 nx0 nx1 nx2 nx3 nx4 r.xl0 4 r.xl1 r.xl2 r.xl3 k hnx01.symm
            simp only [this]
          · rw [hnx0'_eq, hsub01]; simp
          · rfl
      · have hf1 : ((if r.ax1 - rawAx0' r == 1 then 1 else 0) == 1) = false := by simp [h10]
        simp only [hf1, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    rw [hraw_eq]
  ·
    intro _ hbit hnx4 hny3
    unfold stepState
    rw [stepStateDecoded_two]
    dsimp only
    rw [d0, d1, d2, d3, d4, dl0, dl1, dl2, dl3, dy0, dy1, dy2, dy3, dyl0, dyl1, dyl2, dveM, ducf]
    rw [← permMask_or, permMask_bit]
    have hbit' : (((rawNv r ||| (rawNu r ||| rawCf r)) >>> c.val) &&& 1) = 0 := by
      have : (rawNv r ||| (rawNu r ||| rawCf r)) = (rawNv r ||| rawNu r ||| rawCf r) := by
        apply Nat.eq_of_testBit_eq; intro k; simp [Nat.testBit_or, Bool.or_assoc]
      rw [this]; exact hbit
    rw [hbit']
    simp only [show (0 == 1) = false from rfl, Bool.false_eq_true, ↓reduceIte]
    rw [hext4, hext3]
    rcases hnx : extendArm4 (rawAx0' r) r.ax1 r.ax2 r.ax3 r.ax4 r.xl0 r.xl1 r.xl2 r.xl3 c.val with ⟨_nx0, nx1, nx2, nx3, nx4⟩
    rcases hny : extendArm3 r.ay0 r.ay1 r.ay2 r.ay3 r.yl0 r.yl1 r.yl2 c.val with ⟨_ny0, ny1, ny2, ny3⟩
    rw [hnx] at hnx4; rw [hny] at hny3; dsimp only at hnx4 hny3
    simp only [hnx4, hny3, bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    rw [hpc, h1, h2, h3, h4]
    have hcl := closeAndCanon_perm_inv π (nx1 - 1) (nx2 - 1) (nx3 - 1) (4 - 1) 4
      (if ((if r.ax1 - rawAx0' r == 1 then 1 else 0) == 1) && ((if r.ax2 - r.ax1 == 1 then 1 else 0) == 1) then 4 else r.xl1)
      r.xl2 r.xl3 c.val (ny1 - 1) (ny2 - 1) (3 - 1) 3 r.yl1 r.yl2 c.val 0 0 (by decide) (by decide)
    rw [permMask_zero] at hcl
    rw [hcl]
    have hraw_eq :
        closeAndCanon (nx1 - 1) (nx2 - 1) (nx3 - 1) (4 - 1) 4
          (if ((if r.ax1 - rawAx0' r == 1 then 1 else 0) == 1) && ((if r.ax2 - r.ax1 == 1 then 1 else 0) == 1) then 4 else r.xl1)
          r.xl2 r.xl3 c.val (ny1 - 1) (ny2 - 1) (3 - 1) 3 r.yl1 r.yl2 c.val 0 0 =
        rawCode (rawStep r 2 c.val) := by
      have hrhs : rawCode (rawStep r 2 c.val) =
          closeAndCanon (nx1 - 1) (nx2 - 1) (nx3 - 1) (4 - 1) 4 r.xl1 r.xl2 r.xl3 c.val
            (ny1 - 1) (ny2 - 1) (3 - 1) 3 r.yl1 r.yl2 c.val 0 0 := by
        unfold rawCode; rw [rawStep_two]; dsimp only; rw [hnx, hny, hnx4, hny3]
      rw [hrhs]
      by_cases hx : (((if r.ax1 - rawAx0' r == 1 then 1 else 0) == 1) && ((if r.ax2 - r.ax1 == 1 then 1 else 0) == 1)) = true
      · rw [ite_eq_left hx]
        simp only [Bool.and_eq_true, beq_iff_eq] at hx
        have h10 : r.ax1 - rawAx0' r = 1 := by by_contra hne; simp [hne] at hx
        have h21 : r.ax2 - r.ax1 = 1 := by by_contra hne; simp [hne] at hx
        have hnx12 : nx1 ≥ 1 ∧ nx2 = nx1 + 1 := by
          unfold extendArm4 Nat.max at hnx; simp only [Prod.mk.injEq] at hnx
          rcases hnx with ⟨_, rfl, rfl, _, _⟩
          split_ifs <;> omega
        have hstep1 : (nx1 - 1) + 1 = nx2 - 1 := by omega
        have hlow : (if (nx1 - 1 == nx2 - 1) && (nx3 - 1 == nx2 - 1 + 1) then nx2 - 1 - 1 else nx1 - 1) = nx1 - 1 := by
          have : (nx1 - 1 == nx2 - 1) = false := by simp; omega
          simp [this]
        have hsub1 : (nx2 - 1) - (nx1 - 1) = 1 := by omega
        apply closeAndCanon_eq_of_xl0_yl0
        · rw [hlow]
          unfold extBlocked4
          have : ∀ k, extendArm4 (nx1 - 1) (nx2 - 1) (nx3 - 1) (4 - 1) 4 4 r.xl2 r.xl3 c.val k =
              extendArm4 (nx1 - 1) (nx2 - 1) (nx3 - 1) (4 - 1) 4 r.xl1 r.xl2 r.xl3 c.val k :=
            fun k => extendArm4_erase0 _ _ _ _ _ r.xl1 4 _ _ _ k hstep1.symm
          simp only [this]
        · rw [hlow, hsub1]; simp
        · rfl
        · rfl
      · rw [ite_eq_right hx]
    rw [hraw_eq]


noncomputable def replayRaw (r : RawState) :
    List (Fin 3 × Fin 4) → List (Fin 4) × List (Fin 4)
  | [] => ([], [])
  | (m, ec) :: rest =>
      let π := canonPermOf r
      let c : Fin 4 := π.symm ec
      let r' := rawStep r m.val c.val
      let (xs, ys) := replayRaw r' rest
      match m.val with
      | 0 => (c :: xs, ys)
      | 1 => (xs, c :: ys)
      | _ => (c :: xs, c :: ys)

def pathXLen : List (Fin 3 × Fin 4) → ℕ
  | [] => 0
  | (m, _) :: rest => (if m.val = 1 then 0 else 1) + pathXLen rest

def pathYLen : List (Fin 3 × Fin 4) → ℕ
  | [] => 0
  | (m, _) :: rest => (if m.val = 0 then 0 else 1) + pathYLen rest

theorem replayRaw_lengths (r : RawState) :
    ∀ p : List (Fin 3 × Fin 4),
      (replayRaw r p).1.length = pathXLen p ∧ (replayRaw r p).2.length = pathYLen p
  | [] => ⟨rfl, rfl⟩
  | (m, ec) :: rest => by
    have ih := replayRaw_lengths (rawStep r m.val ((canonPermOf r).symm ec).val) rest
    unfold replayRaw pathXLen pathYLen
    fin_cases m <;> simp [ih.1, ih.2] <;> omega


def dpF (X' Y' : List (Fin 4)) (i j : ℕ) : ℕ :=
  lcsLen (X'.take i) (Y'.take j)

def getPad (W : List (Fin 4)) (k : ℕ) : Fin 4 :=
  W.getD k 0

def Admissible (X' Y' : List (Fin 4)) (i j : ℕ) (r : RawState) : Prop :=
  rawValid r ∧
  4 ≤ i ∧ i ≤ X'.length ∧ 4 ≤ j ∧ j ≤ Y'.length ∧
  r.xl0 = (getPad X' (i - 4)).val ∧ r.xl1 = (getPad X' (i - 3)).val ∧
  r.xl2 = (getPad X' (i - 2)).val ∧ r.xl3 = (getPad X' (i - 1)).val ∧
  r.yl0 = (getPad Y' (j - 3)).val ∧ r.yl1 = (getPad Y' (j - 2)).val ∧
  r.yl2 = (getPad Y' (j - 1)).val ∧
  r.ax0 + dpF X' Y' i j ≤ dpF X' Y' (i - 4) j + 4 ∧
  r.ax1 + dpF X' Y' i j ≤ dpF X' Y' (i - 3) j + 4 ∧
  r.ax2 + dpF X' Y' i j ≤ dpF X' Y' (i - 2) j + 4 ∧
  r.ax3 + dpF X' Y' i j ≤ dpF X' Y' (i - 1) j + 4 ∧
  r.ay0 + dpF X' Y' i j ≤ dpF X' Y' i (j - 3) + 3 ∧
  r.ay1 + dpF X' Y' i j ≤ dpF X' Y' i (j - 2) + 3 ∧
  r.ay2 + dpF X' Y' i j ≤ dpF X' Y' i (j - 1) + 3 ∧
  (∀ c : Fin 4, ((r.vm >>> c.val) &&& 1) = 1 →
    dpF X' Y' i j + 1 ≤ lcsLen (X'.take i ++ [c]) (Y'.take j)) ∧
  (∀ c : Fin 4, ((r.um >>> c.val) &&& 1) = 1 →
    dpF X' Y' i j + 1 ≤ lcsLen (X'.take i) (Y'.take j ++ [c]) ∨
    dpF X' Y' i j + 1 ≤ lcsLen (X'.take i ++ [c]) (Y'.take j))

private lemma take_succ_eq_append (W : List (Fin 4)) {k : ℕ} (hk : k < W.length) :
    W.take (k + 1) = W.take k ++ [getPad W k] := by
  have hget : getPad W k = W[k] := by unfold getPad; simp [List.getD_eq_getElem?_getD, hk]
  rw [hget, List.take_add_one]
  simp [List.getElem?_eq_getElem hk]

private lemma extendArm4_dp_bound (X' Y' : List (Fin 4)) {i j : ℕ} (hi4 : 4 ≤ i) (hiL : i ≤ X'.length)
    (_hjL : j < Y'.length) {a0 a1 a2 a3 a4 l0 l1 l2 l3 : ℕ}
    (ha4 : a4 = 4)
    (hstep : a3 ≤ a4 ∧ a4 ≤ a3 + 1 ∧ a2 ≤ a3 ∧ a3 ≤ a2 + 1 ∧ a1 ≤ a2 ∧ a2 ≤ a1 + 1 ∧ a0 ≤ a1 ∧ a1 ≤ a0 + 1)
    (hl : l0 = (getPad X' (i - 4)).val ∧ l1 = (getPad X' (i - 3)).val ∧
          l2 = (getPad X' (i - 2)).val ∧ l3 = (getPad X' (i - 1)).val)
    (hbd : a0 + dpF X' Y' i j ≤ dpF X' Y' (i - 4) j + 4 ∧
           a1 + dpF X' Y' i j ≤ dpF X' Y' (i - 3) j + 4 ∧
           a2 + dpF X' Y' i j ≤ dpF X' Y' (i - 2) j + 4 ∧
           a3 + dpF X' Y' i j ≤ dpF X' Y' (i - 1) j + 4)
    (c : Fin 4) :
    let (n0, n1, n2, n3, n4) := extendArm4 a0 a1 a2 a3 a4 l0 l1 l2 l3 c.val
    n0 + dpF X' Y' i j ≤ lcsLen (X'.take (i - 4)) (Y'.take j ++ [c]) + 4 ∧
    n1 + dpF X' Y' i j ≤ lcsLen (X'.take (i - 3)) (Y'.take j ++ [c]) + 4 ∧
    n2 + dpF X' Y' i j ≤ lcsLen (X'.take (i - 2)) (Y'.take j ++ [c]) + 4 ∧
    n3 + dpF X' Y' i j ≤ lcsLen (X'.take (i - 1)) (Y'.take j ++ [c]) + 4 ∧
    n4 + dpF X' Y' i j ≤ lcsLen (X'.take i) (Y'.take j ++ [c]) + 4 ∧
    n0 ≤ n1 ∧ n1 ≤ n0 + 1 ∧ n1 ≤ n2 ∧ n2 ≤ n1 + 1 ∧
    n2 ≤ n3 ∧ n3 ≤ n2 + 1 ∧ n3 ≤ n4 ∧ n4 ≤ n3 + 1 ∧ a4 ≤ n4 := by
  have h1step : ∀ (k : ℕ) (hk : k < X'.length) (ak ak1 nk : ℕ),
      ak ≤ ak1 → ak1 ≤ ak + 1 →
      ak + dpF X' Y' i j ≤ dpF X' Y' k j + 4 →
      ak1 + dpF X' Y' i j ≤ dpF X' Y' (k + 1) j + 4 →
      nk + dpF X' Y' i j ≤ lcsLen (X'.take k) (Y'.take j ++ [c]) + 4 →
      ak ≤ nk → nk ≤ ak + 1 →
      let nk1 := if (getPad X' k).val == c.val then ak + 1 else Nat.max ak1 nk
      nk1 + dpF X' Y' i j ≤ lcsLen (X'.take (k + 1)) (Y'.take j ++ [c]) + 4 ∧
      nk ≤ nk1 ∧ nk1 ≤ nk + 1 ∧ ak1 ≤ nk1 ∧ nk1 ≤ ak1 + 1 := by
    intro k hk ak ak1 nk h01 h10 hba hba1 hbn hna hna1
    have htk := take_succ_eq_append X' hk
    dsimp only
    by_cases heq : getPad X' k = c
    · have hb : ((getPad X' k).val == c.val) = true := by simp [heq]
      simp only [hb, ↓reduceIte]
      rw [htk, heq, lcsLen_append_singleton_same]
      exact ⟨by unfold dpF at hba ⊢; omega, by omega, by omega, by omega, by omega⟩
    · have hb : ((getPad X' k).val == c.val) = false := by
        simp only [beq_eq_false_iff_ne]; intro h; exact heq (Fin.ext h)
      simp only [hb, Bool.false_eq_true, ↓reduceIte]
      have hm1 : dpF X' Y' (k + 1) j ≤ lcsLen (X'.take (k + 1)) (Y'.take j ++ [c]) :=
        lcsLen_mono (List.Sublist.refl _) (List.sublist_append_left _ _)
      have hm2 : lcsLen (X'.take k) (Y'.take j ++ [c]) ≤ lcsLen (X'.take (k + 1)) (Y'.take j ++ [c]) := by
        rw [htk]; exact lcsLen_mono (List.sublist_append_left _ _) (List.Sublist.refl _)
      unfold Nat.max
      exact ⟨by omega, by omega, by omega, by omega, by omega⟩
  unfold extendArm4
  rw [hl.1, hl.2.1, hl.2.2.1, hl.2.2.2]
  have hn0_bd : a0 + dpF X' Y' i j ≤ lcsLen (X'.take (i - 4)) (Y'.take j ++ [c]) + 4 :=
    le_trans hbd.1 (Nat.add_le_add_right (lcsLen_mono (List.Sublist.refl _) (List.sublist_append_left _ _)) 4)
  have h1 := h1step (i - 4) (by omega) a0 a1 a0 hstep.2.2.2.2.2.2.1 hstep.2.2.2.2.2.2.2
    hbd.1 (by rw [show i - 4 + 1 = i - 3 by omega]; exact hbd.2.1) hn0_bd (le_refl _) (by omega)
  have h2 := h1step (i - 3) (by omega) a1 a2 _ hstep.2.2.2.2.1 hstep.2.2.2.2.2.1
    hbd.2.1 (by rw [show i - 3 + 1 = i - 2 by omega]; exact hbd.2.2.1) (by rw [show i - 4 + 1 = i - 3 by omega] at h1; exact h1.1) h1.2.2.2.1 h1.2.2.2.2
  have h3 := h1step (i - 2) (by omega) a2 a3 _ hstep.2.2.1 hstep.2.2.2.1
    hbd.2.2.1 (by rw [show i - 2 + 1 = i - 1 by omega]; exact hbd.2.2.2) (by rw [show i - 3 + 1 = i - 2 by omega] at h2; exact h2.1) h2.2.2.2.1 h2.2.2.2.2
  have h4 := h1step (i - 1) (by omega) a3 a4 _ hstep.1 hstep.2.1
    hbd.2.2.2 (by rw [show i - 1 + 1 = i by omega, ha4]; omega) (by rw [show i - 2 + 1 = i - 1 by omega] at h3; exact h3.1) h3.2.2.2.1 h3.2.2.2.2
  rw [show i - 4 + 1 = i - 3 by omega] at h1
  rw [show i - 3 + 1 = i - 2 by omega] at h2
  rw [show i - 2 + 1 = i - 1 by omega] at h3
  rw [show i - 1 + 1 = i by omega] at h4
  exact ⟨hn0_bd, h1.1, h2.1, h3.1, h4.1, h1.2.1, h1.2.2.1, h2.2.1, h2.2.2.1, h3.2.1, h3.2.2.1, h4.2.1, h4.2.2.1, h4.2.2.2.1⟩

private lemma extendArm3_dp_bound (X' Y' : List (Fin 4)) {i j : ℕ} (hj3 : 3 ≤ j) (hjL : j ≤ Y'.length)
    (_hiL : i < X'.length) {a0 a1 a2 a3 l0 l1 l2 : ℕ}
    (ha3 : a3 = 3)
    (hstep : a2 ≤ a3 ∧ a3 ≤ a2 + 1 ∧ a1 ≤ a2 ∧ a2 ≤ a1 + 1 ∧ a0 ≤ a1 ∧ a1 ≤ a0 + 1)
    (hl : l0 = (getPad Y' (j - 3)).val ∧ l1 = (getPad Y' (j - 2)).val ∧ l2 = (getPad Y' (j - 1)).val)
    (hbd : a0 + dpF X' Y' i j ≤ dpF X' Y' i (j - 3) + 3 ∧
           a1 + dpF X' Y' i j ≤ dpF X' Y' i (j - 2) + 3 ∧
           a2 + dpF X' Y' i j ≤ dpF X' Y' i (j - 1) + 3)
    (c : Fin 4) :
    let (n0, n1, n2, n3) := extendArm3 a0 a1 a2 a3 l0 l1 l2 c.val
    n0 + dpF X' Y' i j ≤ lcsLen (X'.take i ++ [c]) (Y'.take (j - 3)) + 3 ∧
    n1 + dpF X' Y' i j ≤ lcsLen (X'.take i ++ [c]) (Y'.take (j - 2)) + 3 ∧
    n2 + dpF X' Y' i j ≤ lcsLen (X'.take i ++ [c]) (Y'.take (j - 1)) + 3 ∧
    n3 + dpF X' Y' i j ≤ lcsLen (X'.take i ++ [c]) (Y'.take j) + 3 ∧
    n0 ≤ n1 ∧ n1 ≤ n0 + 1 ∧ n1 ≤ n2 ∧ n2 ≤ n1 + 1 ∧ n2 ≤ n3 ∧ n3 ≤ n2 + 1 ∧ a3 ≤ n3 := by
  have h1step : ∀ (k : ℕ) (hk : k < Y'.length) (ak ak1 nk : ℕ),
      ak ≤ ak1 → ak1 ≤ ak + 1 →
      ak + dpF X' Y' i j ≤ dpF X' Y' i k + 3 →
      ak1 + dpF X' Y' i j ≤ dpF X' Y' i (k + 1) + 3 →
      nk + dpF X' Y' i j ≤ lcsLen (X'.take i ++ [c]) (Y'.take k) + 3 →
      ak ≤ nk → nk ≤ ak + 1 →
      let nk1 := if (getPad Y' k).val == c.val then ak + 1 else Nat.max ak1 nk
      nk1 + dpF X' Y' i j ≤ lcsLen (X'.take i ++ [c]) (Y'.take (k + 1)) + 3 ∧
      nk ≤ nk1 ∧ nk1 ≤ nk + 1 ∧ ak1 ≤ nk1 ∧ nk1 ≤ ak1 + 1 := by
    intro k hk ak ak1 nk h01 h10 hba hba1 hbn hna hna1
    have htk := take_succ_eq_append Y' hk
    dsimp only
    by_cases heq : getPad Y' k = c
    · have hb : ((getPad Y' k).val == c.val) = true := by simp [heq]
      simp only [hb, ↓reduceIte]
      rw [htk, heq, lcsLen_append_singleton_same]
      exact ⟨by unfold dpF at hba ⊢; omega, by omega, by omega, by omega, by omega⟩
    · have hb : ((getPad Y' k).val == c.val) = false := by
        simp only [beq_eq_false_iff_ne]; intro h; exact heq (Fin.ext h)
      simp only [hb, Bool.false_eq_true, ↓reduceIte]
      have hm1 : dpF X' Y' i (k + 1) ≤ lcsLen (X'.take i ++ [c]) (Y'.take (k + 1)) :=
        lcsLen_mono (List.sublist_append_left _ _) (List.Sublist.refl _)
      have hm2 : lcsLen (X'.take i ++ [c]) (Y'.take k) ≤ lcsLen (X'.take i ++ [c]) (Y'.take (k + 1)) := by
        rw [htk]; exact lcsLen_mono (List.Sublist.refl _) (List.sublist_append_left _ _)
      unfold Nat.max
      exact ⟨by omega, by omega, by omega, by omega, by omega⟩
  unfold extendArm3
  rw [hl.1, hl.2.1, hl.2.2]
  have hn0_bd : a0 + dpF X' Y' i j ≤ lcsLen (X'.take i ++ [c]) (Y'.take (j - 3)) + 3 :=
    le_trans hbd.1 (Nat.add_le_add_right (lcsLen_mono (List.sublist_append_left _ _) (List.Sublist.refl _)) 3)
  have h1 := h1step (j - 3) (by omega) a0 a1 a0 hstep.2.2.2.2.1 hstep.2.2.2.2.2
    hbd.1 (by rw [show j - 3 + 1 = j - 2 by omega]; exact hbd.2.1) hn0_bd (le_refl _) (by omega)
  have h2 := h1step (j - 2) (by omega) a1 a2 _ hstep.2.2.1 hstep.2.2.2.1
    hbd.2.1 (by rw [show j - 2 + 1 = j - 1 by omega]; exact hbd.2.2) (by rw [show j - 3 + 1 = j - 2 by omega] at h1; exact h1.1) h1.2.2.2.1 h1.2.2.2.2
  have h3 := h1step (j - 1) (by omega) a2 a3 _ hstep.1 hstep.2.1
    hbd.2.2 (by rw [show j - 1 + 1 = j by omega, ha3]; omega) (by rw [show j - 2 + 1 = j - 1 by omega] at h2; exact h2.1) h2.2.2.2.1 h2.2.2.2.2
  rw [show j - 3 + 1 = j - 2 by omega] at h1
  rw [show j - 2 + 1 = j - 1 by omega] at h2
  rw [show j - 1 + 1 = j by omega] at h3
  exact ⟨hn0_bd, h1.1, h2.1, h3.1, h1.2.1, h1.2.2.1, h2.2.1, h2.2.2.1, h3.2.1, h3.2.2.1, h3.2.2.2.1⟩

private lemma admissible_masks_sound {X' Y' : List (Fin 4)} {i j : ℕ} {r : RawState}
    (hadm : Admissible X' Y' i j r) (hiL : i < X'.length) (hjL : j < Y'.length) :
    (∀ c : Fin 4, ((rawNv r >>> c.val) &&& 1) = 1 →
      dpF X' Y' i j + 1 ≤ lcsLen (X'.take i ++ [c]) (Y'.take j)) ∧
    (∀ c : Fin 4, ((rawCf r >>> c.val) &&& 1) = 1 →
      dpF X' Y' i j + 1 ≤ lcsLen (X'.take i) (Y'.take j ++ [c])) ∧
    (∀ c : Fin 4, ((rawNu r >>> c.val) &&& 1) = 1 →
      dpF X' Y' i j + 1 ≤ lcsLen (X'.take i) (Y'.take j ++ [c]) ∨
      dpF X' Y' i j + 1 ≤ lcsLen (X'.take i ++ [c]) (Y'.take j)) := by
  rcases hadm with ⟨hv, hi4, _, hj4, _, hxl0, hxl1, hxl2, hxl3, hyl0, hyl1, hyl2,
    hax0, hax1, hax2, hax3, hay0, hay1, hay2, hvm_s, hum_s⟩
  have hax0'_le : rawAx0' r ≤ r.ax0 := by
    unfold rawAx0'; split_ifs with h
    · simp only [Bool.and_eq_true, beq_iff_eq] at h; omega
    · exact le_refl _
  have hax0'_step : rawAx0' r ≤ r.ax1 ∧ r.ax1 ≤ rawAx0' r + 1 := by
    unfold rawAx0'; split_ifs with h
    · simp only [Bool.and_eq_true, beq_iff_eq] at h; omega
    · exact ⟨hv.2.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.2.1⟩
  have hrf_s : ∀ c : Fin 4, ((rawRf r >>> c.val) &&& 1) = 1 →
      dpF X' Y' i j + 1 ≤ lcsLen (X'.take i ++ [c]) (Y'.take j) := by
    intro c hc
    have hgt3 : 3 < (extendArm3 r.ay0 r.ay1 r.ay2 r.ay3 r.yl0 r.yl1 r.yl2 c.val).2.2.2 := by
      unfold rawRf extBlocked3 at hc
      fin_cases c <;> (split_ifs at hc <;> omega)
    have hbd := extendArm3_dp_bound X' Y' (by omega) (by omega) hiL hv.2.2.2.2.2.2.2.2.2.1
      ⟨hv.2.2.2.2.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.2.2.2.2.2.1,
       hv.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
      ⟨hyl0, hyl1, hyl2⟩ ⟨hay0, hay1, hay2⟩ c
    rcases he : extendArm3 r.ay0 r.ay1 r.ay2 r.ay3 r.yl0 r.yl1 r.yl2 c.val with ⟨_n0, _n1, _n2, n3⟩
    rw [he] at hgt3 hbd; dsimp only at hgt3 hbd
    have h4 := hbd.2.2.2.1
    omega
  have hcf_s : ∀ c : Fin 4, ((rawCf r >>> c.val) &&& 1) = 1 →
      dpF X' Y' i j + 1 ≤ lcsLen (X'.take i) (Y'.take j ++ [c]) := by
    intro c hc
    have hgt4 : 4 < (extendArm4 (rawAx0' r) r.ax1 r.ax2 r.ax3 r.ax4 r.xl0 r.xl1 r.xl2 r.xl3 c.val).2.2.2.2 := by
      unfold rawCf extBlocked4 at hc
      fin_cases c <;> (split_ifs at hc <;> omega)
    have hbd := extendArm4_dp_bound X' Y' hi4 (by omega) hjL hv.1
      ⟨hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2.1, hv.2.2.2.2.2.2.1, hax0'_step.1, hax0'_step.2⟩
      ⟨hxl0, hxl1, hxl2, hxl3⟩ ⟨by omega, hax1, hax2, hax3⟩ c
    rcases he : extendArm4 (rawAx0' r) r.ax1 r.ax2 r.ax3 r.ax4 r.xl0 r.xl1 r.xl2 r.xl3 c.val with ⟨_n0, _n1, _n2, _n3, n4⟩
    rw [he] at hgt4 hbd; dsimp only at hgt4 hbd
    have h5 := hbd.2.2.2.2.1
    omega
  have hnv_s : ∀ c : Fin 4, ((rawNv r >>> c.val) &&& 1) = 1 →
      dpF X' Y' i j + 1 ≤ lcsLen (X'.take i ++ [c]) (Y'.take j) := by
    intro c hc
    unfold rawNv at hc
    rw [Nat.shiftRight_or_distrib, Nat.and_or_distrib_right] at hc
    have h1 := bit_zero_or_one (r.vm >>> c.val)
    have h2 := bit_zero_or_one (rawRf r >>> c.val)
    rcases h1 with h1 | h1
    · rcases h2 with h2 | h2
      · rw [h1, h2] at hc; simp at hc
      · exact hrf_s c h2
    · exact hvm_s c h1
  refine ⟨hnv_s, hcf_s, fun c hc => ?_⟩
  unfold rawNu at hc
  split_ifs at hc
  · rw [Nat.shiftRight_or_distrib, Nat.and_or_distrib_right, Nat.shiftRight_or_distrib, Nat.and_or_distrib_right] at hc
    have h1 := bit_zero_or_one (r.um >>> c.val)
    have h2 := bit_zero_or_one (rawCf r >>> c.val)
    have h3 := bit_zero_or_one (rawNv r >>> c.val)
    rcases h1 with h1 | h1
    · rcases h2 with h2 | h2
      · rcases h3 with h3 | h3
        · rw [h1, h2, h3] at hc; simp at hc
        · exact Or.inr (hnv_s c h3)
      · exact Or.inl (hcf_s c h2)
    · exact hum_s c h1
  · simp at hc

def canonBacktrackRev (X' Y' : List (Fin 4)) : ℕ → ℕ → List (Fin 3 × Fin 4)
  | i, j =>
      if h : i > 4 ∧ dpF X' Y' (i - 1) j = dpF X' Y' i j then
        (0, getPad X' (i - 1)) :: canonBacktrackRev X' Y' (i - 1) j
      else if h2 : j > 4 ∧ dpF X' Y' i (j - 1) = dpF X' Y' i j then
        (1, getPad Y' (j - 1)) :: canonBacktrackRev X' Y' i (j - 1)
      else if h3 : i > 4 ∧ j > 4 then
        (2, getPad X' (i - 1)) :: canonBacktrackRev X' Y' (i - 1) (j - 1)
      else []
termination_by i j => i + j

def dropLeadingSkips : List (Fin 3 × Fin 4) → List (Fin 3 × Fin 4)
  | [] => []
  | (m, c) :: rest => if m.val = 2 then (m, c) :: rest else dropLeadingSkips rest

def ValidForward (X' Y' : List (Fin 4)) : ℕ → ℕ → ℕ → ℕ → Bool → List (Fin 3 × Fin 4) → Prop
  | i, j, ie, je, _, [] => i = ie ∧ j = je
  | i, j, ie, je, inD, (m, c) :: rest =>
      match m.val with
      | 0 =>
        i < X'.length ∧ getPad X' i = c ∧ dpF X' Y' (i + 1) j = dpF X' Y' i j ∧
        ValidForward X' Y' (i + 1) j ie je true rest
      | 1 =>
        inD = false ∧ j < Y'.length ∧ getPad Y' j = c ∧
        dpF X' Y' i (j + 1) = dpF X' Y' i j ∧
        dpF X' Y' (i - 1) (j + 1) < dpF X' Y' i (j + 1) ∧
        ValidForward X' Y' i (j + 1) ie je false rest
      | _ =>
        i < X'.length ∧ j < Y'.length ∧ getPad X' i = c ∧ getPad Y' j = c ∧
        dpF X' Y' (i + 1) (j + 1) = dpF X' Y' i j + 1 ∧
        dpF X' Y' (i + 1) j < dpF X' Y' (i + 1) (j + 1) ∧
        dpF X' Y' i (j + 1) < dpF X' Y' (i + 1) (j + 1) ∧
        ValidForward X' Y' (i + 1) (j + 1) ie je false rest

def countM : List (Fin 3 × Fin 4) → ℕ
  | [] => 0
  | (m, _) :: rest => (if m.val = 2 then 1 else 0) + countM rest

theorem validForward_append {X' Y' : List (Fin 4)} :
    ∀ {i j i1 j1 i2 j2 : ℕ} {d0 d1 : Bool} {p1 p2 : List (Fin 3 × Fin 4)},
      ValidForward X' Y' i j i1 j1 d0 p1 →
      (p1 = [] → d1 = d0) →
      (∀ m c, p1.getLast? = some (m, c) → d1 = (m.val == 0)) →
      ValidForward X' Y' i1 j1 i2 j2 d1 p2 →
      ValidForward X' Y' i j i2 j2 d0 (p1 ++ p2)
  | i, j, i1, j1, i2, j2, d0, d1, [], p2, h1, hnil, _, h2 => by
    rcases h1 with ⟨rfl, rfl⟩
    rw [hnil rfl] at h2; exact h2
  | i, j, i1, j1, i2, j2, d0, d1, (m, c) :: rest, p2, h1, _, hlast, h2 => by
    have hlast_rest : ∀ m' c', rest.getLast? = some (m', c') → d1 = (m'.val == 0) := by
      intro m' c' hr
      have : ((m, c) :: rest).getLast? = some (m', c') := by
        cases rest with
        | nil => simp at hr
        | cons _ _ => simpa using hr
      exact hlast m' c' this
    fin_cases m
    · rcases h1 with ⟨hi, hc, hf, hrest⟩
      refine ⟨hi, hc, hf, validForward_append hrest ?_ hlast_rest h2⟩
      intro hr; subst hr; exact hlast 0 c rfl
    · rcases h1 with ⟨hd0, hj, hc, hf, hlt, hrest⟩
      refine ⟨hd0, hj, hc, hf, hlt, validForward_append hrest ?_ hlast_rest h2⟩
      intro hr; subst hr; exact hlast 1 c rfl
    · rcases h1 with ⟨hi, hj, hcx, hcy, hf, hl1, hl2, hrest⟩
      refine ⟨hi, hj, hcx, hcy, hf, hl1, hl2, validForward_append hrest ?_ hlast_rest h2⟩
      intro hr; subst hr; exact hlast 2 c rfl

private lemma backtrack_valid_aux (X' Y' : List (Fin 4))
    (hX0 : X'.take 4 = [0, 0, 0, 0]) (hY0 : Y'.take 4 = [0, 0, 0, 0])
    (_hXL : 4 ≤ X'.length) (hYL : 4 ≤ Y'.length) :
    ∀ (s i j : ℕ), i + j = s → 4 ≤ i → i ≤ X'.length → 4 ≤ j → j ≤ Y'.length →
      let rev := canonBacktrackRev X' Y' i j
      let fwd := rev.reverse
      ValidForward X' Y' 4 4 i j false fwd ∧
      countM fwd + 4 = dpF X' Y' i j ∧
      pathXLen fwd = i - 4 ∧ pathYLen fwd = j - 4 ∧
      (rev.head?.map Prod.fst = some 0 → ∀ (m : Fin 3) (c : Fin 4), fwd.getLast? = some (m, c) → m.val = 0) ∧
      (∀ (c : Fin 4), rev.head? = some (1, c) → dpF X' Y' (i - 1) j < dpF X' Y' i j) := by
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro i j hs hi4 hiL hj4 hjL
    unfold canonBacktrackRev
    have hdp4j : ∀ jj, 4 ≤ jj → jj ≤ Y'.length → dpF X' Y' 4 jj = 4 := by
      intro jj hjj _hjL'
      unfold dpF
      have hle : lcsLen (X'.take 4) (Y'.take jj) ≤ 4 :=
        (lcsLen_le_left (X'.take 4) (Y'.take jj)).trans (by rw [hX0]; decide)
      have hge : 4 ≤ lcsLen (X'.take 4) (Y'.take jj) := by
        have hsub : [0, 0, 0, 0] <+ Y'.take jj := by
          have : Y'.take 4 <+ Y'.take jj := take_sublist_take Y' hjj
          rwa [hY0] at this
        have hsubX : [0, 0, 0, 0] <+ X'.take 4 := by rw [hX0]
        have := sublist_length_le_lcsLen hsubX hsub
        simpa using this
      omega
    have hdp3j : ∀ jj, 4 ≤ jj → jj ≤ Y'.length → dpF X' Y' 3 jj = 3 := by
      intro jj hjj _hjL'
      unfold dpF
      have hX3 : X'.take 3 = [0, 0, 0] := by
        have := congrArg (List.take 3) hX0; rw [List.take_take] at this; simpa using this
      have hle : lcsLen (X'.take 3) (Y'.take jj) ≤ 3 :=
        (lcsLen_le_left (X'.take 3) (Y'.take jj)).trans (by rw [hX3]; decide)
      have hge : 3 ≤ lcsLen (X'.take 3) (Y'.take jj) := by
        have hsub : [0, 0, 0] <+ Y'.take jj := by
          have : Y'.take 4 <+ Y'.take jj := take_sublist_take Y' hjj
          rw [hY0] at this
          exact (List.Sublist.cons (0 : Fin 4) (List.Sublist.refl [0, 0, 0])).trans this
        have hsubX : [0, 0, 0] <+ X'.take 3 := by rw [hX3]
        have := sublist_length_le_lcsLen hsubX hsub
        simpa using this
      omega
    have hdpi4 : ∀ ii, 4 ≤ ii → ii ≤ X'.length → dpF X' Y' ii 4 = 4 := by
      intro ii hii _hiL'
      unfold dpF
      have hle : lcsLen (X'.take ii) (Y'.take 4) ≤ 4 :=
        (lcsLen_le_right (X'.take ii) (Y'.take 4)).trans (by rw [hY0]; decide)
      have hge : 4 ≤ lcsLen (X'.take ii) (Y'.take 4) := by
        have hsub : [0, 0, 0, 0] <+ X'.take ii := by
          have : X'.take 4 <+ X'.take ii := take_sublist_take X' hii
          rwa [hX0] at this
        have hsubY : [0, 0, 0, 0] <+ Y'.take 4 := by rw [hY0]
        have := sublist_length_le_lcsLen hsub hsubY
        simpa using this
      omega
    have hcount_app : ∀ a b, countM (a ++ b) = countM a + countM b := by
      intro a b; induction a with | nil => simp [countM] | cons x xs ih => simp [countM, ih]; omega
    have hxlen_app : ∀ a b, pathXLen (a ++ b) = pathXLen a + pathXLen b := by
      intro a b; induction a with | nil => simp [pathXLen] | cons x xs ih => simp [pathXLen, ih]; omega
    have hylen_app : ∀ a b, pathYLen (a ++ b) = pathYLen a + pathYLen b := by
      intro a b; induction a with | nil => simp [pathYLen] | cons x xs ih => simp [pathYLen, ih]; omega
    by_cases h1 : i > 4 ∧ dpF X' Y' (i - 1) j = dpF X' Y' i j
    · rw [dite_eq_left_of_eq_true (eq_true h1)]; dsimp only; rw [List.reverse_cons]
      obtain ⟨hv, hcm, hxl, hyl, _, _⟩ := ih (i - 1 + j) (by omega) (i - 1) j rfl (by omega) (by omega) hj4 hjL
      have hstep : ValidForward X' Y' (i - 1) j i j (match (canonBacktrackRev X' Y' (i - 1) j).reverse.getLast? with | none => false | some (m, _) => m.val == 0) [(0, getPad X' (i - 1))] := by
        refine ⟨by omega, rfl, ?_, by omega, rfl⟩
        rw [show i - 1 + 1 = i by omega]; exact h1.2.symm
      refine ⟨validForward_append hv (fun hnil => by rw [hnil]; rfl) (fun m c hl => by rw [hl]) hstep, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hcount_app]; simp [countM]; omega
      · rw [hxlen_app]; simp [pathXLen]; omega
      · rw [hylen_app]; simp [pathYLen]; omega
      · intro _ m c hl; simp at hl; rcases hl with ⟨rfl, _⟩; rfl
      · intro c hc; simp at hc
    · rw [dite_eq_right_of_eq_false (eq_false h1)]
      by_cases h2 : j > 4 ∧ dpF X' Y' i (j - 1) = dpF X' Y' i j
      · rw [dite_eq_left_of_eq_true (eq_true h2)]; dsimp only; rw [List.reverse_cons]
        obtain ⟨hv, hcm, hxl, hyl, _, _⟩ := ih (i + (j - 1)) (by omega) i (j - 1) rfl hi4 hiL (by omega) (by omega)
        have hlt_up : dpF X' Y' (i - 1) j < dpF X' Y' i j := by
          by_cases hi5 : i > 4
          · have hne : dpF X' Y' (i - 1) j ≠ dpF X' Y' i j := fun heq => h1 ⟨hi5, heq⟩
            have hle : dpF X' Y' (i - 1) j ≤ dpF X' Y' i j :=
              lcsLen_mono (take_sublist_take X' (by omega)) (List.Sublist.refl _)
            omega
          · have hi_eq4 : i = 4 := by omega
            subst hi_eq4; rw [hdp3j j hj4 hjL, hdp4j j hj4 hjL]; omega
        have hnotD : (canonBacktrackRev X' Y' i (j - 1)).head?.map Prod.fst ≠ some 0 := by
          intro hD
          unfold canonBacktrackRev at hD
          by_cases hp : i > 4 ∧ dpF X' Y' (i - 1) (j - 1) = dpF X' Y' i (j - 1)
          · have hmono : dpF X' Y' (i - 1) (j - 1) ≤ dpF X' Y' (i - 1) j :=
              lcsLen_mono (List.Sublist.refl _) (take_sublist_take Y' (by omega))
            omega
          · rw [dite_eq_right_of_eq_false (eq_false hp)] at hD
            split_ifs at hD <;> simp at hD
        have hd_false : (match (canonBacktrackRev X' Y' i (j - 1)).reverse.getLast? with
            | none => false | some (m, _) => m.val == 0) = false := by
          cases hrev : canonBacktrackRev X' Y' i (j - 1) with
          | nil => rfl
          | cons hd tl =>
            rw [hrev] at hnotD
            simp only [List.reverse_cons, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
              List.getLast?_singleton]
            have hne0 : hd.1 ≠ 0 := by intro h0; apply hnotD; simp [h0]
            have : hd.1.val ≠ 0 := fun h => hne0 (Fin.ext h)
            simp [this]
        have hstep : ValidForward X' Y' i (j - 1) i j
            (match (canonBacktrackRev X' Y' i (j - 1)).reverse.getLast? with | none => false | some (m, _) => m.val == 0)
            [(1, getPad Y' (j - 1))] := by
          refine ⟨hd_false, by omega, rfl, ?_, ?_, rfl, by omega⟩
          · rw [show j - 1 + 1 = j by omega]; exact h2.2.symm
          · rw [show j - 1 + 1 = j by omega]; exact hlt_up
        refine ⟨validForward_append hv (fun hnil => by rw [hnil]; rfl) (fun m c hl => by rw [hl]) hstep, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hcount_app]; simp [countM]; omega
        · rw [hxlen_app]; simp [pathXLen]; omega
        · rw [hylen_app]; simp [pathYLen]; omega
        · intro h; simp at h
        · intro _ _; exact hlt_up
      · rw [dite_eq_right_of_eq_false (eq_false h2)]
        by_cases h3 : i > 4 ∧ j > 4
        · rw [dite_eq_left_of_eq_true (eq_true h3)]; dsimp only; rw [List.reverse_cons]
          obtain ⟨hv, hcm, hxl, hyl, _, _⟩ := ih (i - 1 + (j - 1)) (by omega) (i - 1) (j - 1) rfl (by omega) (by omega) (by omega) (by omega)
          have hlt_up : dpF X' Y' (i - 1) j < dpF X' Y' i j := by
            have hne : dpF X' Y' (i - 1) j ≠ dpF X' Y' i j := fun heq => h1 ⟨h3.1, heq⟩
            have hle : dpF X' Y' (i - 1) j ≤ dpF X' Y' i j :=
              lcsLen_mono (take_sublist_take X' (by omega)) (List.Sublist.refl _)
            omega
          have hlt_left : dpF X' Y' i (j - 1) < dpF X' Y' i j := by
            have hne : dpF X' Y' i (j - 1) ≠ dpF X' Y' i j := fun heq => h2 ⟨h3.2, heq⟩
            have hle : dpF X' Y' i (j - 1) ≤ dpF X' Y' i j :=
              lcsLen_mono (List.Sublist.refl _) (take_sublist_take Y' (by omega))
            omega
          have htkx := take_succ_eq_append X' (k := i - 1) (by omega)
          have htky := take_succ_eq_append Y' (k := j - 1) (by omega)
          rw [show i - 1 + 1 = i by omega] at htkx
          rw [show j - 1 + 1 = j by omega] at htky
          have hmatch : getPad X' (i - 1) = getPad Y' (j - 1) ∧ dpF X' Y' i j = dpF X' Y' (i - 1) (j - 1) + 1 := by
            by_cases heq : getPad X' (i - 1) = getPad Y' (j - 1)
            · refine ⟨heq, ?_⟩
              unfold dpF; rw [htkx, htky, heq, lcsLen_append_singleton_same]
            · exfalso
              have hne : dpF X' Y' i j = max (dpF X' Y' (i - 1) j) (dpF X' Y' i (j - 1)) := by
                unfold dpF; rw [htkx, htky, lcsLen_append_singleton_ne heq, ← htkx, ← htky]
              omega
          have hstep : ValidForward X' Y' (i - 1) (j - 1) i j
              (match (canonBacktrackRev X' Y' (i - 1) (j - 1)).reverse.getLast? with | none => false | some (m, _) => m.val == 0)
              [(2, getPad X' (i - 1))] := by
            refine ⟨by omega, by omega, rfl, hmatch.1.symm, ?_, ?_, ?_, by omega, by omega⟩
            · rw [show i - 1 + 1 = i by omega, show j - 1 + 1 = j by omega]; exact hmatch.2
            · rw [show i - 1 + 1 = i by omega, show j - 1 + 1 = j by omega]; exact hlt_left
            · rw [show i - 1 + 1 = i by omega, show j - 1 + 1 = j by omega]; exact hlt_up
          refine ⟨validForward_append hv (fun hnil => by rw [hnil]; rfl) (fun m c hl => by rw [hl]) hstep, ?_, ?_, ?_, ?_, ?_⟩
          · rw [hcount_app]; simp [countM]; omega
          · rw [hxlen_app]; simp [pathXLen]; omega
          · rw [hylen_app]; simp [pathYLen]; omega
          · intro h; simp at h
          · intro c hc; simp at hc
        ·
          rw [dite_eq_right_of_eq_false (eq_false h3)]; dsimp only; rw [List.reverse_nil]
          have hij : i = 4 ∧ j = 4 := by
            by_cases hi5 : i > 4
            · have hj_eq4 : j = 4 := by omega
              subst hj_eq4
              exfalso; apply h1; exact ⟨hi5, by rw [hdpi4 (i - 1) (by omega) (by omega), hdpi4 i hi4 hiL]⟩
            · have hi_eq4 : i = 4 := by omega
              subst hi_eq4
              by_cases hj5 : j > 4
              · exfalso; apply h2; exact ⟨hj5, by rw [hdp4j (j - 1) (by omega) (by omega), hdp4j j hj4 hjL]⟩
              · omega
          rcases hij with ⟨rfl, rfl⟩
          refine ⟨⟨rfl, rfl⟩, ?_, rfl, rfl, fun h => by simp at h, fun c hc => by simp at hc⟩
          simp [countM, hdp4j 4 (le_refl 4) hYL]

private lemma rawCode_ne_zero_of_ne15 (r : RawState)
    (hne : ((rawNv r ||| rawNu r ||| rawCf r) &&& 15) ≠ 15) : rawCode r ≠ 0 := by
  have hbf : (((rawNv r ||| rawNu r ||| rawCf r) &&& 15) == 15) = false := by simp [hne]
  set ax0' := rawAx0' r
  set nv := rawNv r
  set nu := rawNu r
  set xd0 := if r.ax1 - ax0' == 1 then 1 else 0
  set xd1 := if r.ax2 - r.ax1 == 1 then 1 else 0
  set yd0 := if r.ay1 - r.ay0 == 1 then 1 else 0
  set xl0' := if xd0 == 1 then 4 else r.xl0
  set xl1' := if xd0 == 1 && xd1 == 1 then 4 else r.xl1
  set yl0' := if yd0 == 1 then 4 else r.yl0
  rcases hr1 : mapAssign (4, 4, 4, 4, 0) xl0' with ⟨st1, l0⟩
  rcases hr2 : mapAssign st1 xl1' with ⟨st2, l1⟩
  rcases hr3 : mapAssign st2 r.xl2 with ⟨st3, l2⟩
  rcases hr4 : mapAssign st3 r.xl3 with ⟨st4, l3⟩
  rcases hr5 : mapAssign st4 yl0' with ⟨st5, y0⟩
  rcases hr6 : mapAssign st5 r.yl1 with ⟨st6, y1⟩
  rcases hr7 : mapAssign st6 r.yl2 with ⟨st7, y2⟩
  rcases hr8 : mapMask st7 nv with ⟨st8, vm'⟩
  rcases hr9 : mapMask st8 nu with ⟨st9, um'⟩
  have hcode := closeAndCanon_unfold r.ax0 r.ax1 r.ax2 r.ax3 r.ax4 r.xl0 r.xl1 r.xl2 r.xl3
    r.ay0 r.ay1 r.ay2 r.ay3 r.yl0 r.yl1 r.yl2 r.vm r.um hbf
    st1 l0 st2 l1 st3 l2 st4 l3 st5 y0 st6 y1 st7 y2 st8 vm' st9 um'
    hr1 hr2 hr3 hr4 hr5 hr6 hr7 hr8 hr9
  change closeAndCanon r.ax0 r.ax1 r.ax2 r.ax3 r.ax4 r.xl0 r.xl1 r.xl2 r.xl3
    r.ay0 r.ay1 r.ay2 r.ay3 r.yl0 r.yl1 r.yl2 r.vm r.um ≠ 0
  rw [hcode]; unfold packState; dsimp only; omega

private lemma pathWeightR_cons (u : Nat) (ed : Fin 3 × Fin 4) (p_rest : List (Fin 3 × Fin 4))
    (hne : (stepState (stateCode u) ed.1.val ed.2.val).1 ≠ 0) :
    pathWeightR u (fun k : Fin (ed :: p_rest).length => (ed :: p_rest)[k]) =
      edgeWeightR u ed * pathWeightR (edgeNextState u ed) (fun k : Fin p_rest.length => p_rest[k]) := by
  change pathWeightR u (fun k : Fin (p_rest.length + 1) => (ed :: p_rest)[k.val]) = _
  rw [pathWeightR]
  simp only [Fin.val_zero, List.getElem_cons_zero, hne, ↓reduceIte, Fin.val_succ, List.getElem_cons_succ]
  rfl

private lemma edgeWeightR_eq_skip (u : Nat) (e : Fin 3 × Fin 4) (hm : e.1.val ≠ 2)
    (nc l1 l2 : Nat) (hst : stepState (stateCode u) e.1.val e.2.val = (nc, l1, l2)) (hne : nc ≠ 0) :
    edgeWeightR u e = zR * (aR ^ l1 * bR ^ l2) := by
  unfold edgeWeightR; rw [hst]; dsimp only
  rw [ite_eq_right hne]
  have : e.1.val = 0 ∨ e.1.val = 1 := by have := e.1.isLt; omega
  rcases this with h | h <;> rw [h] <;> rfl

private lemma edgeWeightR_eq_match (u : Nat) (e : Fin 3 × Fin 4) (hm : e.1.val = 2)
    (nc l1 l2 : Nat) (hst : stepState (stateCode u) e.1.val e.2.val = (nc, l1, l2)) (hne : nc ≠ 0) :
    edgeWeightR u e = (zR ^ 2 * lamR⁻¹) * (aR ^ l1 * bR ^ l2) := by
  unfold edgeWeightR; rw [hst]; dsimp only
  rw [ite_eq_right hne, hm]; rfl

private lemma replay_validForward (X' Y' : List (Fin 4))
    (_hXL : 4 ≤ X'.length) (_hYL : 4 ≤ Y'.length) :
    ∀ (moves : List (Fin 3 × Fin 4)) (i j ie je : ℕ) (inD : Bool) (r : RawState) (u : Nat),
      ValidForward X' Y' i j ie je inD moves →
      Admissible X' Y' i j r →
      (inD = false → r.um = 0) →
      u < numStates → rawCode r = stateCode u →
      (moves = [] ∨ ∃ c', moves.getLast? = some (2, c')) →
      ∃ (p : List (Fin 3 × Fin 4)) (uEnd : Nat),
        p.length = moves.length ∧
        pathXLen p = ie - i ∧ pathYLen p = je - j ∧
        (replayRaw r p).1 = (X'.drop i).take (ie - i) ∧
        (replayRaw r p).2 = (Y'.drop j).take (je - j) ∧
        uEnd < numStates ∧
        pathWeightR u (fun k : Fin p.length => p[k]) =
          zR ^ ((ie - i) + (je - j)) * (lamR⁻¹) ^ (countM moves) *
          listLagWeight (getPad X' (i - 2)) (getPad X' (i - 1)) ((X'.drop i).take (ie - i)) *
          listLagWeight (getPad Y' (j - 2)) (getPad Y' (j - 1)) ((Y'.drop j).take (je - j)) := by
  intro moves
  induction moves with
  | nil =>
    intro i j ie je _ r u hvf _ _ hu _ _
    rcases hvf with ⟨rfl, rfl⟩
    refine ⟨[], u, rfl, by simp [pathXLen], by simp [pathYLen], by simp [replayRaw], by simp [replayRaw], hu, ?_⟩
    simp [pathWeightR, countM, listLagWeight]
  | cons mv rest ih =>
    intro i j ie je inD r u hvf hadm hum0 hu hcode hlastM
    rcases mv with ⟨m, c⟩
    have hv : rawValid r := hadm.1
    have hhalive : rawCode r ≠ 0 := by
      have hmin : minStateV ≤ stateV u := (cw_state_spec u hu).1
      intro hzero
      have hfut : ∀ (ms : List (Fin 3 × Fin 4)) (ii jj : ℕ) (d : Bool),
          ValidForward X' Y' ii jj ie je d ms →
          (∃ c', ms.getLast? = some (2, c')) →
          ∃ i' j' c', ii ≤ i' ∧ jj ≤ j' ∧ i' < X'.length ∧ j' < Y'.length ∧
            dpF X' Y' i' j' = dpF X' Y' ii jj ∧
            dpF X' Y' (i' + 1) (j' + 1) = dpF X' Y' i' j' + 1 ∧
            getPad X' i' = c' ∧ getPad Y' j' = c' ∧
            dpF X' Y' (i' + 1) j' < dpF X' Y' (i' + 1) (j' + 1) ∧
            dpF X' Y' i' (j' + 1) < dpF X' Y' (i' + 1) (j' + 1) := by
        intro ms
        induction ms with
        | nil => intro _ _ _ _ ⟨_, h⟩; simp at h
        | cons x xs ihx =>
          intro ii jj d hvf' hlm
          rcases x with ⟨mm, cc⟩
          fin_cases mm
          · rcases hvf' with ⟨hii, _, hfeq, hrest⟩
            have hlm' : ∃ c', xs.getLast? = some (2, c') := by
              cases xs with
              | nil => rcases hlm with ⟨c', hc'⟩; simp at hc'
              | cons _ _ => simpa using hlm
            obtain ⟨i', j', c', hi', hj', hiL', hjL', hf', h1, h2, h3, h4, h5⟩ := ihx (ii + 1) jj true hrest hlm'
            exact ⟨i', j', c', by omega, hj', hiL', hjL', by omega, h1, h2, h3, h4, h5⟩
          · rcases hvf' with ⟨_, hjj, _, hfeq, _, hrest⟩
            have hlm' : ∃ c', xs.getLast? = some (2, c') := by
              cases xs with
              | nil => rcases hlm with ⟨c', hc'⟩; simp at hc'
              | cons _ _ => simpa using hlm
            obtain ⟨i', j', c', hi', hj', hiL', hjL', hf', h1, h2, h3, h4, h5⟩ := ihx ii (jj + 1) false hrest hlm'
            exact ⟨i', j', c', hi', by omega, hiL', hjL', by omega, h1, h2, h3, h4, h5⟩
          · rcases hvf' with ⟨hii, hjj, hcx, hcy, hfeq, hl1, hl2, _⟩
            exact ⟨ii, jj, cc, le_refl _, le_refl _, hii, hjj, rfl, hfeq, hcx, hcy, hl1, hl2⟩
      have hlm : ∃ c', ((m, c) :: rest).getLast? = some (2, c') :=
        hlastM.resolve_left (List.cons_ne_nil _ _)
      obtain ⟨i', j', c', hi', hj', hiL', hjL', hfeq, hfeq1, hcx, hcy, hl1, hl2⟩ := hfut ((m, c) :: rest) i j inD hvf hlm
      have hms := admissible_masks_sound hadm (by omega) (by omega)
      have hc'_not : (((rawNv r ||| rawNu r ||| rawCf r) >>> c'.val) &&& 1) = 0 := by
        have hmonoX : lcsLen (X'.take i ++ [c']) (Y'.take j) ≤ dpF X' Y' (i' + 1) j' := by
          unfold dpF
          have htk := take_succ_eq_append X' hiL'
          rw [htk, hcx]
          have hsubX : X'.take i ++ [c'] <+ X'.take i' ++ [c'] :=
            (take_sublist_take X' hi').append (List.Sublist.refl [c'])
          have hsubY : Y'.take j <+ Y'.take j' := by
            exact take_sublist_take Y' hj'
          exact lcsLen_mono hsubX hsubY
        have hmonoY : lcsLen (X'.take i) (Y'.take j ++ [c']) ≤ dpF X' Y' i' (j' + 1) := by
          unfold dpF
          have htk := take_succ_eq_append Y' hjL'
          rw [htk, hcy]
          have hsubX : X'.take i <+ X'.take i' := by
            exact take_sublist_take X' hi'
          have hsubY : Y'.take j ++ [c'] <+ Y'.take j' ++ [c'] :=
            (take_sublist_take Y' hj').append (List.Sublist.refl [c'])
          exact lcsLen_mono hsubX hsubY
        have hnot1 : ((rawNv r >>> c'.val) &&& 1) = 0 := by
          have := bit_zero_or_one ((rawNv r >>> c'.val))
          rcases this with h | h
          · exact h
          · have := hms.1 c' h; omega
        have hnot2 : ((rawCf r >>> c'.val) &&& 1) = 0 := by
          have := bit_zero_or_one ((rawCf r >>> c'.val))
          rcases this with h | h
          · exact h
          · have := hms.2.1 c' h; omega
        have hnot3 : ((rawNu r >>> c'.val) &&& 1) = 0 := by
          have := bit_zero_or_one ((rawNu r >>> c'.val))
          rcases this with h | h
          · exact h
          · rcases hms.2.2 c' h with ha | hb <;> omega
        rw [Nat.shiftRight_or_distrib, Nat.and_or_distrib_right, Nat.shiftRight_or_distrib, Nat.and_or_distrib_right,
            hnot1, hnot2, hnot3]; rfl
      have hne15 : ((rawNv r ||| rawNu r ||| rawCf r) &&& 15) ≠ 15 := by
        intro h15
        have hbit1 : ((((rawNv r ||| rawNu r ||| rawCf r) &&& 15) >>> c'.val) &&& 1) = ((15 >>> c'.val) &&& 1) := by
          rw [h15]
        rw [Nat.shiftRight_and_distrib] at hbit1
        have h15c : ((15 >>> c'.val) &&& 1) = 1 := by fin_cases c' <;> decide
        have hc0 : (((rawNv r ||| rawNu r ||| rawCf r) >>> c'.val) &&& 1) = 0 := hc'_not
        have : ((((rawNv r ||| rawNu r ||| rawCf r) >>> c'.val) &&& (15 >>> c'.val)) &&& 1) = 0 := by
          have hcomm : (((rawNv r ||| rawNu r ||| rawCf r) >>> c'.val) &&& (15 >>> c'.val)) &&& 1 =
              (((rawNv r ||| rawNu r ||| rawCf r) >>> c'.val) &&& 1) &&& (15 >>> c'.val) := by
            apply Nat.eq_of_testBit_eq; intro k; simp only [Nat.testBit_and]; exact Bool.and_right_comm _ _ _
          rw [hcomm, hc0]; simp
        omega
      exact rawCode_ne_zero_of_ne15 r hne15 hzero
    have halive_of_fut : ∀ (r' : RawState) (ii jj : ℕ) (ms : List (Fin 3 × Fin 4)) (d : Bool),
        Admissible X' Y' ii jj r' → ValidForward X' Y' ii jj ie je d ms →
        (∃ c', ms.getLast? = some (2, c')) → rawCode r' ≠ 0 := by
      intro r' ii jj ms d hadm' hvf' hlm' hzero
      have hfut : ∀ (ms : List (Fin 3 × Fin 4)) (i0 j0 : ℕ) (d0 : Bool),
          ValidForward X' Y' i0 j0 ie je d0 ms →
          (∃ c', ms.getLast? = some (2, c')) →
          ∃ i' j' c', i0 ≤ i' ∧ j0 ≤ j' ∧ i' < X'.length ∧ j' < Y'.length ∧
            dpF X' Y' i' j' = dpF X' Y' i0 j0 ∧
            dpF X' Y' (i' + 1) (j' + 1) = dpF X' Y' i' j' + 1 ∧
            getPad X' i' = c' ∧ getPad Y' j' = c' ∧
            dpF X' Y' (i' + 1) j' < dpF X' Y' (i' + 1) (j' + 1) ∧
            dpF X' Y' i' (j' + 1) < dpF X' Y' (i' + 1) (j' + 1) := by
        intro ms
        induction ms with
        | nil => intro _ _ _ _ ⟨_, h⟩; simp at h
        | cons x xs ihx =>
          intro i0 j0 d0 hvf0 hlm0
          rcases x with ⟨mm, cc⟩
          fin_cases mm
          · rcases hvf0 with ⟨hi0, _, hfeq, hrest⟩
            have hlm1 : ∃ c', xs.getLast? = some (2, c') := by
              cases xs with | nil => rcases hlm0 with ⟨c', hc'⟩; simp at hc' | cons _ _ => simpa using hlm0
            obtain ⟨i', j', c', hi', hj', hiL', hjL', hf', h1, h2, h3, h4, h5⟩ := ihx (i0 + 1) j0 true hrest hlm1
            exact ⟨i', j', c', by omega, hj', hiL', hjL', by omega, h1, h2, h3, h4, h5⟩
          · rcases hvf0 with ⟨_, hj0, _, hfeq, _, hrest⟩
            have hlm1 : ∃ c', xs.getLast? = some (2, c') := by
              cases xs with | nil => rcases hlm0 with ⟨c', hc'⟩; simp at hc' | cons _ _ => simpa using hlm0
            obtain ⟨i', j', c', hi', hj', hiL', hjL', hf', h1, h2, h3, h4, h5⟩ := ihx i0 (j0 + 1) false hrest hlm1
            exact ⟨i', j', c', hi', by omega, hiL', hjL', by omega, h1, h2, h3, h4, h5⟩
          · rcases hvf0 with ⟨hi0, hj0, hcx, hcy, hfeq, hl1, hl2, _⟩
            exact ⟨i0, j0, cc, le_refl _, le_refl _, hi0, hj0, rfl, hfeq, hcx, hcy, hl1, hl2⟩
      obtain ⟨i', j', c', hi', hj', hiL', hjL', hfeq, hfeq1, hcx, hcy, hl1, hl2⟩ := hfut ms ii jj d hvf' hlm'
      have hms := admissible_masks_sound hadm' (by omega) (by omega)
      have hc'_not : (((rawNv r' ||| rawNu r' ||| rawCf r') >>> c'.val) &&& 1) = 0 := by
        have hmonoX : lcsLen (X'.take ii ++ [c']) (Y'.take jj) ≤ dpF X' Y' (i' + 1) j' := by
          unfold dpF; rw [take_succ_eq_append X' hiL', hcx]
          exact lcsLen_mono ((take_sublist_take X' hi').append (List.Sublist.refl [c']))
            (take_sublist_take Y' hj')
        have hmonoY : lcsLen (X'.take ii) (Y'.take jj ++ [c']) ≤ dpF X' Y' i' (j' + 1) := by
          unfold dpF; rw [take_succ_eq_append Y' hjL', hcy]
          exact lcsLen_mono (take_sublist_take X' hi')
            ((take_sublist_take Y' hj').append (List.Sublist.refl [c']))
        have hnot1 : ((rawNv r' >>> c'.val) &&& 1) = 0 := by
          have := bit_zero_or_one ((rawNv r' >>> c'.val))
          rcases this with h | h; exact h; have := hms.1 c' h; omega
        have hnot2 : ((rawCf r' >>> c'.val) &&& 1) = 0 := by
          have := bit_zero_or_one ((rawCf r' >>> c'.val))
          rcases this with h | h; exact h; have := hms.2.1 c' h; omega
        have hnot3 : ((rawNu r' >>> c'.val) &&& 1) = 0 := by
          have := bit_zero_or_one ((rawNu r' >>> c'.val))
          rcases this with h | h; exact h; rcases hms.2.2 c' h with ha | hb <;> omega
        rw [Nat.shiftRight_or_distrib, Nat.and_or_distrib_right, Nat.shiftRight_or_distrib, Nat.and_or_distrib_right,
            hnot1, hnot2, hnot3]; rfl
      have hne15 : ((rawNv r' ||| rawNu r' ||| rawCf r') &&& 15) ≠ 15 := by
        intro h15
        have hbit1 : ((((rawNv r' ||| rawNu r' ||| rawCf r') &&& 15) >>> c'.val) &&& 1) = ((15 >>> c'.val) &&& 1) := by rw [h15]
        rw [Nat.shiftRight_and_distrib] at hbit1
        have h15c : ((15 >>> c'.val) &&& 1) = 1 := by fin_cases c' <;> decide
        have : ((((rawNv r' ||| rawNu r' ||| rawCf r') >>> c'.val) &&& (15 >>> c'.val)) &&& 1) = 0 := by
          have hcomm : (((rawNv r' ||| rawNu r' ||| rawCf r') >>> c'.val) &&& (15 >>> c'.val)) &&& 1 =
              (((rawNv r' ||| rawNu r' ||| rawCf r') >>> c'.val) &&& 1) &&& (15 >>> c'.val) := by
            apply Nat.eq_of_testBit_eq; intro k; simp only [Nat.testBit_and]; exact Bool.and_right_comm _ _ _
          rw [hcomm, hc'_not]; simp
        omega
      exact rawCode_ne_zero_of_ne15 r' hne15 hzero
    set π := canonPermOf r
    set ed : Fin 3 × Fin 4 := (m, π c)
    have hstep_bridge := stepState_rawCode r hv hhalive m c
    have hcw := (cw_state_spec u hu).2.2.1 ed
    have hdrop_step : ∀ (W : List (Fin 4)) (a b : ℕ), a < b → b ≤ W.length →
        (W.drop a).take (b - a) = getPad W a :: (W.drop (a + 1)).take (b - (a + 1)) := by
      intro W a b hab hbL
      have haL : a < W.length := by omega
      have hget : getPad W a = W[a] := by unfold getPad; simp [List.getD_eq_getElem?_getD, haL]
      rw [hget, show b - a = (b - (a + 1)) + 1 by omega, List.drop_eq_getElem_cons haL, List.take_succ_cons]
    have hlag_cast : ∀ (p2 p1 cc : Fin 4),
        aR ^ (if p1.val == cc.val then 1 else 0) * bR ^ (if p2.val == cc.val then 1 else 0) =
        lagFactor p2 p1 cc := by
      intro p2 p1 cc
      unfold lagFactor
      have h1 : (p1.val == cc.val) = decide (cc = p1) := by
        by_cases h : cc = p1
        · subst h; simp
        · have : p1.val ≠ cc.val := fun hv => h (Fin.ext hv.symm)
          simp [h, this]
      have h2 : (p2.val == cc.val) = decide (cc = p2) := by
        by_cases h : cc = p2
        · subst h; simp
        · have : p2.val ≠ cc.val := fun hv => h (Fin.ext hv.symm)
          simp [h, this]
      rw [h1, h2]
      by_cases hc1 : cc = p1 <;> by_cases hc2 : cc = p2 <;> simp [hc1, hc2]
    fin_cases m
    ·
      rcases hvf with ⟨hiL, hcx, hfeq, hrest⟩
      have hrest_lm : ∃ c', rest.getLast? = some (2, c') := by
        cases rest with
        | nil => rcases hlastM with h | ⟨c', hc'⟩; simp at h; simp at hc'
        | cons _ _ => rcases hlastM with h | ⟨c', hc'⟩; simp at h; exact ⟨c', by simpa using hc'⟩
      have hje_ge : j ≤ je := by
        have hgo : ∀ (ms : List (Fin 3 × Fin 4)) (ii jj : ℕ) (d : Bool), ValidForward X' Y' ii jj ie je d ms → ii ≤ ie ∧ jj ≤ je := by
          intro ms; induction ms with
          | nil => intro _ _ _ ⟨h1, h2⟩; omega
          | cons x xs ihx =>
            intro ii jj d hvf0; rcases x with ⟨mm, _⟩
            fin_cases mm
            · rcases hvf0 with ⟨_, _, _, hr⟩; have := ihx _ _ _ hr; omega
            · rcases hvf0 with ⟨_, _, _, _, _, hr⟩; have := ihx _ _ _ hr; omega
            · rcases hvf0 with ⟨_, _, _, _, _, _, _, hr⟩; have := ihx _ _ _ hr; omega
        exact (hgo _ _ _ _ hrest).2
      have hie_gt : i < ie := by
        have hgo : ∀ (ms : List (Fin 3 × Fin 4)) (ii jj : ℕ) (d : Bool), ValidForward X' Y' ii jj ie je d ms → ii ≤ ie := by
          intro ms; induction ms with
          | nil => intro _ _ _ ⟨h1, _⟩; omega
          | cons x xs ihx =>
            intro ii jj d hvf0; rcases x with ⟨mm, _⟩
            fin_cases mm
            · rcases hvf0 with ⟨_, _, _, hr⟩; have := ihx _ _ _ hr; omega
            · rcases hvf0 with ⟨_, _, _, _, _, hr⟩; have := ihx _ _ _ hr; omega
            · rcases hvf0 with ⟨_, _, _, _, _, _, _, hr⟩; have := ihx _ _ _ hr; omega
        have := hgo _ _ _ _ hrest; omega
      have hjL_lt : j < Y'.length := by
        have hgo : ∀ (ms : List (Fin 3 × Fin 4)) (ii jj : ℕ) (d : Bool), ValidForward X' Y' ii jj ie je d ms →
            (∃ c', ms.getLast? = some (2, c')) → jj < Y'.length := by
          intro ms; induction ms with
          | nil => intro _ _ _ _ ⟨_, h⟩; simp at h
          | cons x xs ihx =>
            intro ii jj d hvf0 hlm0; rcases x with ⟨mm, _⟩
            fin_cases mm
            · rcases hvf0 with ⟨_, _, _, hr⟩
              cases xs with | nil => rcases hlm0 with ⟨_, h⟩; simp at h | cons _ _ => exact ihx _ _ _ hr (by simpa using hlm0)
            · rcases hvf0 with ⟨_, hj0, _, _, _, _⟩; exact hj0
            · rcases hvf0 with ⟨_, hj0, _, _, _, _, _, _⟩; exact hj0
        exact hgo _ _ _ _ hrest hrest_lm
      have hms := admissible_masks_sound hadm hiL hjL_lt
      have htkx := take_succ_eq_append X' hiL
      have hbit0 : ((rawNv r >>> c.val) &&& 1) = 0 := by
        have := bit_zero_or_one ((rawNv r >>> c.val))
        rcases this with h | h; exact h
        have hge := hms.1 c h
        rw [← hcx, ← htkx] at hge; unfold dpF at hfeq hge; omega
      have hext3_bd := extendArm3_dp_bound X' Y' (by have := hadm.2.2.2.1; omega) hadm.2.2.2.2.1 hiL hv.2.2.2.2.2.2.2.2.2.1
        ⟨hv.2.2.2.2.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hv.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
        ⟨hadm.2.2.2.2.2.2.2.2.2.1, hadm.2.2.2.2.2.2.2.2.2.2.1, hadm.2.2.2.2.2.2.2.2.2.2.2.1⟩
        ⟨hadm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hadm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hadm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩ c
      have hny3 : (extendArm3 r.ay0 r.ay1 r.ay2 r.ay3 r.yl0 r.yl1 r.yl2 c.val).2.2.2 = 3 := by
        rcases hny : extendArm3 r.ay0 r.ay1 r.ay2 r.ay3 r.yl0 r.yl1 r.yl2 c.val with ⟨n0, n1, n2, n3⟩
        rw [hny] at hext3_bd; dsimp only at hext3_bd ⊢
        have h1 := hext3_bd.2.2.2.1
        have hge3 := hext3_bd.2.2.2.2.2.2.2.2.2.2
        have hay3 := hv.2.2.2.2.2.2.2.2.2.1
        rw [← hcx, ← htkx] at h1; unfold dpF at hfeq h1; omega
      set r' := rawStep r 0 c.val
      have hadm' : Admissible X' Y' (i + 1) j r' := by
        rcases hadm with ⟨hv0, hi4, hiL0, hj4, hjL0, hxl0, hxl1, hxl2, hxl3, hyl0, hyl1, hyl2,
          hax0, hax1, hax2, hax3, hay0, hay1, hay2, hvm_s, hum_s⟩
        obtain ⟨hrf, hcf, hnv, hnu⟩ := rawMasks_lt16 r hv0
        have h1c_lt : (1 <<< c.val) < 16 := by have := c.isLt; generalize c.val = k at *; interval_cases k <;> decide
        rcases hny : extendArm3 r.ay0 r.ay1 r.ay2 r.ay3 r.yl0 r.yl1 r.yl2 c.val with ⟨n0, n1, n2, n3⟩
        rw [hny] at hext3_bd hny3; dsimp only at hext3_bd hny3
        rcases hext3_bd with ⟨he0, he1, he2, _he3, hs01, hs10, hs12, hs21, hs23, hs32, _hge3⟩
        rcases hv0 with ⟨hax4, hax3a, hax3b, hax2a, hax2b, hax1a, hax1b, _hax0a, _hax0b,
          _hay3, _hay2a, _hay2b, _hay1a, _hay1b, _hay0a, _hay0b, _hxl0v, hxl1v, hxl2v, hxl3v, hyl0v, hyl1v, hyl2v, _hvmv, _humv⟩
        have hr' : r' = ({
            ax0 := r.ax1, ax1 := r.ax2, ax2 := r.ax3, ax3 := r.ax4, ax4 := 4,
            xl0 := r.xl1, xl1 := r.xl2, xl2 := r.xl3, xl3 := c.val,
            ay0 := n0, ay1 := n1, ay2 := n2, ay3 := n3,
            yl0 := r.yl0, yl1 := r.yl1, yl2 := r.yl2,
            vm := rawNv r, um := rawNu r ||| rawCf r ||| (1 <<< c.val) } : RawState) := by
          dsimp only [r']; rw [rawStep_zero, hny]
        rw [hr']; unfold Admissible rawValid; dsimp only
        refine ⟨⟨rfl, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
          hny3, by omega, by omega, by omega, by omega, by omega, by omega,
          hxl1v, hxl2v, hxl3v, c.isLt, hyl0v, hyl1v, hyl2v,
          hnv, Nat.or_lt_two_pow (n := 4) (Nat.or_lt_two_pow (n := 4) hnu hcf) h1c_lt⟩,
          by omega, by omega, hj4, hjL0,
          by rw [show i + 1 - 4 = i - 3 by omega]; exact hxl1,
          by rw [show i + 1 - 3 = i - 2 by omega]; exact hxl2,
          by rw [show i + 1 - 2 = i - 1 by omega]; exact hxl3,
          by rw [show i + 1 - 1 = i by omega, hcx],
          hyl0, hyl1, hyl2,
          by rw [show i + 1 - 4 = i - 3 by omega, hfeq]; exact hax1,
          by rw [show i + 1 - 3 = i - 2 by omega, hfeq]; exact hax2,
          by rw [show i + 1 - 2 = i - 1 by omega, hfeq]; exact hax3,
          by rw [show i + 1 - 1 = i by omega, hfeq, hax4]; omega,
          by rw [hfeq]; unfold dpF; rw [htkx, hcx]; exact he0,
          by rw [hfeq]; unfold dpF; rw [htkx, hcx]; exact he1,
          by rw [hfeq]; unfold dpF; rw [htkx, hcx]; exact he2,
          ?_, ?_⟩
        · intro d hd
          have h1 := hms.1 d hd
          have hsubX : X'.take i <+ X'.take (i + 1) := by rw [htkx]; exact List.sublist_append_left _ _
          have hsub : X'.take i ++ [d] <+ X'.take (i + 1) ++ [d] := hsubX.append (List.Sublist.refl [d])
          have hmono := lcsLen_mono hsub (List.Sublist.refl (Y'.take j))
          omega
        · intro d hd
          rw [Nat.shiftRight_or_distrib, Nat.and_or_distrib_right, Nat.shiftRight_or_distrib, Nat.and_or_distrib_right] at hd
          have hsubX : X'.take i <+ X'.take (i + 1) := by rw [htkx]; exact List.sublist_append_left _ _
          have hsubXd : X'.take i ++ [d] <+ X'.take (i + 1) ++ [d] := hsubX.append (List.Sublist.refl [d])
          have ha := bit_zero_or_one ((rawNu r >>> d.val))
          have hb := bit_zero_or_one ((rawCf r >>> d.val))
          have hc' := bit_zero_or_one (((1 <<< c.val) >>> d.val))
          rcases ha with ha | ha
          · rcases hb with hb | hb
            · rcases hc' with hc' | hc'
              · rw [ha, hb, hc'] at hd; simp at hd
              · have hdc : d = c := by
                  by_contra hne
                  have h0 : (((1 <<< c.val) >>> d.val) &&& 1) = 0 := by
                    have : d.val ≠ c.val := fun hv => hne (Fin.ext hv)
                    revert this; fin_cases c <;> fin_cases d <;> decide
                  omega
                subst hdc; left; rw [htkx, hcx, lcsLen_append_singleton_same]; unfold dpF at hfeq ⊢; omega
            · left; have := hms.2.1 d hb; have := lcsLen_mono hsubX (List.Sublist.refl (Y'.take j ++ [d])); omega
          · rcases hms.2.2 d ha with h1 | h2
            · left; have := lcsLen_mono hsubX (List.Sublist.refl (Y'.take j ++ [d])); omega
            · right; have := lcsLen_mono hsubXd (List.Sublist.refl (Y'.take j)); omega
      have hne_next : rawCode r' ≠ 0 := halive_of_fut r' (i + 1) j rest true hadm' hrest hrest_lm
      have hstep_eq := hstep_bridge.1 rfl hbit0 hny3
      rw [hcode] at hstep_eq
      have hst_ne : (stepState (stateCode u) ed.1.val ed.2.val).1 ≠ 0 := by
        change (stepState (stateCode u) 0 (π c).val).1 ≠ 0; rw [hstep_eq]; exact hne_next
      obtain ⟨hu', hcode'⟩ := hcw hst_ne
      change stateCode (edgeNextState u ed) = (stepState (stateCode u) 0 (π c).val).1 at hcode'
      rw [hstep_eq] at hcode'; dsimp only at hcode'
      obtain ⟨p_rest, uEnd, hlen, hpx, hpy, hrepX, hrepY, huEnd, hpw⟩ :=
        ih (i + 1) j ie je true r' (edgeNextState u ed) hrest hadm' (fun h => by simp at h) hu' hcode'.symm (Or.inr hrest_lm)
      refine ⟨ed :: p_rest, uEnd, by simp [hlen], by simp [pathXLen, hpx, ed]; omega, by simp [pathYLen, hpy, ed], ?_, ?_, huEnd, ?_⟩
      · simp only [replayRaw, ed, π, Equiv.symm_apply_apply]
        change c :: (replayRaw r' p_rest).1 = _
        rw [hrepX, hdrop_step X' i ie hie_gt (by
          have hgo : ∀ (ms : List (Fin 3 × Fin 4)) (ii jj : ℕ) (d : Bool), ValidForward X' Y' ii jj ie je d ms → ii ≤ X'.length → ie ≤ X'.length := by
            intro ms; induction ms with
            | nil => intro _ _ _ ⟨h1, _⟩ h; omega
            | cons x xs ihx =>
              intro ii jj d hvf0 h; rcases x with ⟨mm, _⟩
              fin_cases mm
              · rcases hvf0 with ⟨h1, _, _, hr⟩; exact ihx _ _ _ hr (by omega)
              · rcases hvf0 with ⟨_, _, _, _, _, hr⟩; exact ihx _ _ _ hr h
              · rcases hvf0 with ⟨h1, _, _, _, _, _, _, hr⟩; exact ihx _ _ _ hr (by omega)
          exact hgo _ _ _ _ hrest (by omega)), hcx]
      · simp only [replayRaw, ed, π, Equiv.symm_apply_apply]; exact hrepY
      ·
        have hpw_cons := pathWeightR_cons u ed p_rest hst_ne
        rw [hpw_cons, hpw]
        have hew : edgeWeightR u ed = zR * lagFactor (getPad X' (i - 2)) (getPad X' (i - 1)) c := by
          have he1 := edgeWeightR_eq_skip u ed (by simp [ed]) _ _ _ hstep_eq hne_next
          rw [he1, hadm.2.2.2.2.2.2.2.1, hadm.2.2.2.2.2.2.2.2.1, hlag_cast]
        rw [hew, hdrop_step X' i ie hie_gt (by
          have hgo : ∀ (ms : List (Fin 3 × Fin 4)) (ii jj : ℕ) (d : Bool), ValidForward X' Y' ii jj ie je d ms → ii ≤ X'.length → ie ≤ X'.length := by
            intro ms; induction ms with
            | nil => intro _ _ _ ⟨h1, _⟩ h; omega
            | cons x xs ihx =>
              intro ii jj d hvf0 h; rcases x with ⟨mm, _⟩
              fin_cases mm
              · rcases hvf0 with ⟨h1, _, _, hr⟩; exact ihx _ _ _ hr (by omega)
              · rcases hvf0 with ⟨_, _, _, _, _, hr⟩; exact ihx _ _ _ hr h
              · rcases hvf0 with ⟨h1, _, _, _, _, _, _, hr⟩; exact ihx _ _ _ hr (by omega)
          exact hgo _ _ _ _ hrest (by omega)), hcx]
        simp only [listLagWeight, countM, show (0 : Nat) ≠ 2 by decide, ↓reduceIte, zero_add,
          show i + 1 - 2 = i - 1 by omega, show i + 1 - 1 = i by omega, hcx]
        have hexp : ie - i + (je - j) = (ie - (i + 1) + (je - j)) + 1 := by omega
        rw [hexp, pow_succ']; ring
    ·
      rcases hvf with ⟨hinD_f, hjL, hcy, hfeq, hlt_up, hrest⟩
      have hrest_lm : ∃ c', rest.getLast? = some (2, c') := by
        cases rest with
        | nil => rcases hlastM with h | ⟨c', hc'⟩; simp at h; simp at hc'
        | cons _ _ => rcases hlastM with h | ⟨c', hc'⟩; simp at h; exact ⟨c', by simpa using hc'⟩
      have hum_eq0 : r.um = 0 := hum0 hinD_f
      have hje_gt : j < je := by
        have hgo : ∀ (ms : List (Fin 3 × Fin 4)) (ii jj : ℕ) (d : Bool), ValidForward X' Y' ii jj ie je d ms → jj ≤ je := by
          intro ms; induction ms with
          | nil => intro _ _ _ ⟨_, h2⟩; omega
          | cons x xs ihx =>
            intro ii jj d hvf0; rcases x with ⟨mm, _⟩
            fin_cases mm
            · rcases hvf0 with ⟨_, _, _, hr⟩; exact ihx _ _ _ hr
            · rcases hvf0 with ⟨_, _, _, _, _, hr⟩; have := ihx _ _ _ hr; omega
            · rcases hvf0 with ⟨_, _, _, _, _, _, _, hr⟩; have := ihx _ _ _ hr; omega
        have := hgo _ _ _ _ hrest; omega
      have hie_ge : i ≤ ie := by
        have hgo : ∀ (ms : List (Fin 3 × Fin 4)) (ii jj : ℕ) (d : Bool), ValidForward X' Y' ii jj ie je d ms → ii ≤ ie := by
          intro ms; induction ms with
          | nil => intro _ _ _ ⟨h1, _⟩; omega
          | cons x xs ihx =>
            intro ii jj d hvf0; rcases x with ⟨mm, _⟩
            fin_cases mm
            · rcases hvf0 with ⟨_, _, _, hr⟩; have := ihx _ _ _ hr; omega
            · rcases hvf0 with ⟨_, _, _, _, _, hr⟩; exact ihx _ _ _ hr
            · rcases hvf0 with ⟨_, _, _, _, _, _, _, hr⟩; have := ihx _ _ _ hr; omega
        exact hgo _ _ _ _ hrest
      have hiL_lt : i < X'.length := by
        have hgo : ∀ (ms : List (Fin 3 × Fin 4)) (ii jj : ℕ) (d : Bool), ValidForward X' Y' ii jj ie je d ms →
            (∃ c', ms.getLast? = some (2, c')) → ii < X'.length := by
          intro ms; induction ms with
          | nil => intro _ _ _ _ ⟨_, h⟩; simp at h
          | cons x xs ihx =>
            intro ii jj d hvf0 hlm0; rcases x with ⟨mm, _⟩
            fin_cases mm
            · rcases hvf0 with ⟨hi0, _, _, _⟩; exact hi0
            · rcases hvf0 with ⟨_, _, _, _, _, hr⟩
              cases xs with | nil => rcases hlm0 with ⟨_, h⟩; simp at h | cons _ _ => exact ihx _ _ _ hr (by simpa using hlm0)
            · rcases hvf0 with ⟨hi0, _, _, _, _, _, _, _⟩; exact hi0
        exact hgo _ _ _ _ hrest hrest_lm
      have hms := admissible_masks_sound hadm hiL_lt hjL
      have htky := take_succ_eq_append Y' hjL
      have hax0'_le : rawAx0' r ≤ r.ax0 := by
        unfold rawAx0'; split_ifs with h; simp only [Bool.and_eq_true, beq_iff_eq] at h; omega; exact le_refl _
      have hax0'_step : rawAx0' r ≤ r.ax1 ∧ r.ax1 ≤ rawAx0' r + 1 := by
        unfold rawAx0'; split_ifs with h; simp only [Bool.and_eq_true, beq_iff_eq] at h; omega
        exact ⟨hv.2.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.2.1⟩
      have hext4_bd := extendArm4_dp_bound X' Y' hadm.2.1 hadm.2.2.1 hjL hv.1
        ⟨hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2.1, hv.2.2.2.2.2.2.1, hax0'_step.1, hax0'_step.2⟩
        ⟨hadm.2.2.2.2.2.1, hadm.2.2.2.2.2.2.1, hadm.2.2.2.2.2.2.2.1, hadm.2.2.2.2.2.2.2.2.1⟩
        ⟨by have := hadm.2.2.2.2.2.2.2.2.2.2.2.2.1; omega,
         hadm.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hadm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hadm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩ c
      have hnx43 : (extendArm4 (rawAx0' r) r.ax1 r.ax2 r.ax3 r.ax4 r.xl0 r.xl1 r.xl2 r.xl3 c.val).2.2.2.2 = 4 ∧
          (extendArm4 (rawAx0' r) r.ax1 r.ax2 r.ax3 r.ax4 r.xl0 r.xl1 r.xl2 r.xl3 c.val).2.2.2.1 < 4 := by
        rcases hnx : extendArm4 (rawAx0' r) r.ax1 r.ax2 r.ax3 r.ax4 r.xl0 r.xl1 r.xl2 r.xl3 c.val with ⟨n0, n1, n2, n3, n4⟩
        rw [hnx] at hext4_bd; dsimp only at hext4_bd ⊢
        have h4 := hext4_bd.2.2.2.2.1; have h3 := hext4_bd.2.2.2.1
        have hge4 := hext4_bd.2.2.2.2.2.2.2.2.2.2.2.2.2
        have hax4 := hv.1
        rw [← hcy, ← htky] at h4 h3; unfold dpF at hfeq hlt_up h4 h3; omega
      set r' := rawStep r 1 c.val
      have hadm' : Admissible X' Y' i (j + 1) r' := by
        rcases hadm with ⟨hv0, hi4, hiL0, hj4, hjL0, hxl0, hxl1, hxl2, hxl3, hyl0, hyl1, hyl2,
          hax0, hax1, hax2, hax3, hay0, hay1, hay2, hvm_s, hum_s⟩
        obtain ⟨_, _, hnv, _⟩ := rawMasks_lt16 r hv0
        have h1c_lt : (1 <<< c.val) < 16 := by have := c.isLt; generalize c.val = k at *; interval_cases k <;> decide
        rcases hnx : extendArm4 (rawAx0' r) r.ax1 r.ax2 r.ax3 r.ax4 r.xl0 r.xl1 r.xl2 r.xl3 c.val with ⟨n0, n1, n2, n3, n4⟩
        rw [hnx] at hext4_bd hnx43; dsimp only at hext4_bd hnx43
        rcases hext4_bd with ⟨he0, he1, he2, he3, _he4, hs01, hs10, hs12, hs21, hs23, hs32, hs34, hs43, _hge4⟩
        rcases hv0 with ⟨_hax4, _hax3a, _hax3b, _hax2a, _hax2b, _hax1a, _hax1b, _hax0a, _hax0b,
          hay3, hay2a, hay2b, hay1a, hay1b, _hay0a, _hay0b, hxl0v, hxl1v, hxl2v, hxl3v, _hyl0v, hyl1v, hyl2v, _hvmv, _humv⟩
        have hr' : r' = ({
            ax0 := n0, ax1 := n1, ax2 := n2, ax3 := n3, ax4 := n4,
            xl0 := r.xl0, xl1 := r.xl1, xl2 := r.xl2, xl3 := r.xl3,
            ay0 := r.ay1, ay1 := r.ay2, ay2 := r.ay3, ay3 := 3,
            yl0 := r.yl1, yl1 := r.yl2, yl2 := c.val,
            vm := rawNv r ||| (1 <<< c.val), um := 0 } : RawState) := by
          dsimp only [r']; rw [rawStep_one]; dsimp only; rw [hnx]
        rw [hr']; unfold Admissible rawValid; dsimp only
        refine ⟨⟨hnx43.1, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
          rfl, by omega, by omega, by omega, by omega, by omega, by omega,
          hxl0v, hxl1v, hxl2v, hxl3v, hyl1v, hyl2v, c.isLt,
          Nat.or_lt_two_pow (n := 4) hnv h1c_lt, by decide⟩,
          hi4, hiL0, by omega, by omega,
          hxl0, hxl1, hxl2, hxl3,
          by rw [show j + 1 - 3 = j - 2 by omega]; exact hyl1,
          by rw [show j + 1 - 2 = j - 1 by omega]; exact hyl2,
          by rw [show j + 1 - 1 = j by omega, hcy],
          by rw [hfeq]; unfold dpF; rw [htky, hcy]; exact he0,
          by rw [hfeq]; unfold dpF; rw [htky, hcy]; exact he1,
          by rw [hfeq]; unfold dpF; rw [htky, hcy]; exact he2,
          by rw [hfeq]; unfold dpF; rw [htky, hcy]; exact he3,
          by rw [show j + 1 - 3 = j - 2 by omega, hfeq]; exact hay1,
          by rw [show j + 1 - 2 = j - 1 by omega, hfeq]; exact hay2,
          by rw [show j + 1 - 1 = j by omega, hfeq, hay3]; omega,
          ?_, fun d hd => by simp at hd⟩
        intro d hd
        rw [Nat.shiftRight_or_distrib, Nat.and_or_distrib_right] at hd
        have ha := bit_zero_or_one ((rawNv r >>> d.val))
        have hb := bit_zero_or_one (((1 <<< c.val) >>> d.val))
        rcases ha with ha | ha
        · rcases hb with hb | hb
          · rw [ha, hb] at hd; simp at hd
          · have hdc : d = c := by
              by_contra hne
              have h0 : (((1 <<< c.val) >>> d.val) &&& 1) = 0 := by
                have : d.val ≠ c.val := fun hv => hne (Fin.ext hv)
                revert this; fin_cases c <;> fin_cases d <;> decide
              omega
            subst hdc; rw [htky, hcy, lcsLen_append_singleton_same]; unfold dpF at hfeq ⊢; omega
        · have h1 := hms.1 d ha
          have hsubY : Y'.take j <+ Y'.take (j + 1) := by rw [htky]; exact List.sublist_append_left _ _
          have := lcsLen_mono (List.Sublist.refl (X'.take i ++ [d])) hsubY
          omega
      have hne_next : rawCode r' ≠ 0 := halive_of_fut r' i (j + 1) rest false hadm' hrest hrest_lm
      have hstep_eq := hstep_bridge.2.1 rfl hum_eq0 hnx43.1 hnx43.2
      rw [hcode] at hstep_eq
      have hst_ne : (stepState (stateCode u) ed.1.val ed.2.val).1 ≠ 0 := by
        change (stepState (stateCode u) 1 (π c).val).1 ≠ 0; rw [hstep_eq]; exact hne_next
      obtain ⟨hu', hcode'⟩ := hcw hst_ne
      change stateCode (edgeNextState u ed) = (stepState (stateCode u) 1 (π c).val).1 at hcode'
      rw [hstep_eq] at hcode'; dsimp only at hcode'
      obtain ⟨p_rest, uEnd, hlen, hpx, hpy, hrepX, hrepY, huEnd, hpw⟩ :=
        ih i (j + 1) ie je false r' (edgeNextState u ed) hrest hadm' (fun _ => rfl) hu' hcode'.symm (Or.inr hrest_lm)
      have hje_le : je ≤ Y'.length := by
        have hgo : ∀ (ms : List (Fin 3 × Fin 4)) (ii jj : ℕ) (d : Bool), ValidForward X' Y' ii jj ie je d ms → jj ≤ Y'.length → je ≤ Y'.length := by
          intro ms; induction ms with
          | nil => intro _ _ _ ⟨_, h2⟩ h; omega
          | cons x xs ihx =>
            intro ii jj d hvf0 h; rcases x with ⟨mm, _⟩
            fin_cases mm
            · rcases hvf0 with ⟨_, _, _, hr⟩; exact ihx _ _ _ hr h
            · rcases hvf0 with ⟨_, h1, _, _, _, hr⟩; exact ihx _ _ _ hr (by omega)
            · rcases hvf0 with ⟨_, h1, _, _, _, _, _, hr⟩; exact ihx _ _ _ hr (by omega)
        exact hgo _ _ _ _ hrest (by omega)
      refine ⟨ed :: p_rest, uEnd, by simp [hlen], by simp [pathXLen, hpx, ed], by simp [pathYLen, hpy, ed]; omega, ?_, ?_, huEnd, ?_⟩
      · simp only [replayRaw, ed, π, Equiv.symm_apply_apply]; exact hrepX
      · simp only [replayRaw, ed, π, Equiv.symm_apply_apply]
        change c :: (replayRaw r' p_rest).2 = _
        rw [hrepY, hdrop_step Y' j je hje_gt hje_le, hcy]
      · have hpw_cons := pathWeightR_cons u ed p_rest hst_ne
        rw [hpw_cons, hpw]
        have hew : edgeWeightR u ed = zR * lagFactor (getPad Y' (j - 2)) (getPad Y' (j - 1)) c := by
          have he1 := edgeWeightR_eq_skip u ed (by simp [ed]) _ _ _ hstep_eq hne_next
          rw [he1, hadm.2.2.2.2.2.2.2.2.2.2.1, hadm.2.2.2.2.2.2.2.2.2.2.2.1, hlag_cast]
        rw [hew, hdrop_step Y' j je hje_gt hje_le, hcy]
        simp only [listLagWeight, countM, show (1 : Nat) ≠ 2 by decide, ↓reduceIte, zero_add,
          show j + 1 - 2 = j - 1 by omega, show j + 1 - 1 = j by omega, hcy]
        have hexp : ie - i + (je - j) = (ie - i + (je - (j + 1))) + 1 := by omega
        rw [hexp, pow_succ']; ring
    ·
      rcases hvf with ⟨hiL, hjL, hcx, hcy, hfeq, hl1, hl2, hrest⟩
      have hrest_lm : rest = [] ∨ ∃ c', rest.getLast? = some (2, c') := by
        cases rest with
        | nil => exact Or.inl rfl
        | cons _ _ => rcases hlastM with h | ⟨c', hc'⟩; simp at h; exact Or.inr ⟨c', by simpa using hc'⟩
      have hms := admissible_masks_sound hadm hiL hjL
      have htkx := take_succ_eq_append X' hiL
      have htky := take_succ_eq_append Y' hjL
      have hbit0 : (((rawNv r ||| rawNu r ||| rawCf r) >>> c.val) &&& 1) = 0 := by
        have h1 : ((rawNv r >>> c.val) &&& 1) = 0 := by
          have := bit_zero_or_one ((rawNv r >>> c.val))
          rcases this with h | h; exact h
          have hge := hms.1 c h; rw [← hcx, ← htkx] at hge; unfold dpF at hl1 hfeq hge; omega
        have h2 : ((rawCf r >>> c.val) &&& 1) = 0 := by
          have := bit_zero_or_one ((rawCf r >>> c.val))
          rcases this with h | h; exact h
          have hge := hms.2.1 c h; rw [← hcy, ← htky] at hge; unfold dpF at hl2 hfeq hge; omega
        have h3 : ((rawNu r >>> c.val) &&& 1) = 0 := by
          have := bit_zero_or_one ((rawNu r >>> c.val))
          rcases this with h | h; exact h
          rcases hms.2.2 c h with ha | hb
          · rw [← hcy, ← htky] at ha; unfold dpF at hl2 hfeq ha; omega
          · rw [← hcx, ← htkx] at hb; unfold dpF at hl1 hfeq hb; omega
        rw [Nat.shiftRight_or_distrib, Nat.and_or_distrib_right, Nat.shiftRight_or_distrib, Nat.and_or_distrib_right,
            h1, h2, h3]; rfl
      have hax0'_le : rawAx0' r ≤ r.ax0 := by
        unfold rawAx0'; split_ifs with h; simp only [Bool.and_eq_true, beq_iff_eq] at h; omega; exact le_refl _
      have hax0'_step : rawAx0' r ≤ r.ax1 ∧ r.ax1 ≤ rawAx0' r + 1 := by
        unfold rawAx0'; split_ifs with h; simp only [Bool.and_eq_true, beq_iff_eq] at h; omega
        exact ⟨hv.2.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.2.1⟩
      have hext4_bd := extendArm4_dp_bound X' Y' hadm.2.1 hadm.2.2.1 hjL hv.1
        ⟨hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2.1, hv.2.2.2.2.2.2.1, hax0'_step.1, hax0'_step.2⟩
        ⟨hadm.2.2.2.2.2.1, hadm.2.2.2.2.2.2.1, hadm.2.2.2.2.2.2.2.1, hadm.2.2.2.2.2.2.2.2.1⟩
        ⟨by have := hadm.2.2.2.2.2.2.2.2.2.2.2.2.1; omega,
         hadm.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hadm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hadm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩ c
      have hext3_bd := extendArm3_dp_bound X' Y' (by have := hadm.2.2.2.1; omega) hadm.2.2.2.2.1 hiL hv.2.2.2.2.2.2.2.2.2.1
        ⟨hv.2.2.2.2.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hv.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
        ⟨hadm.2.2.2.2.2.2.2.2.2.1, hadm.2.2.2.2.2.2.2.2.2.2.1, hadm.2.2.2.2.2.2.2.2.2.2.2.1⟩
        ⟨hadm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hadm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hadm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩ c
      have hnx4 : (extendArm4 (rawAx0' r) r.ax1 r.ax2 r.ax3 r.ax4 r.xl0 r.xl1 r.xl2 r.xl3 c.val).2.2.2.2 = 4 := by
        rcases hnx : extendArm4 (rawAx0' r) r.ax1 r.ax2 r.ax3 r.ax4 r.xl0 r.xl1 r.xl2 r.xl3 c.val with ⟨n0, n1, n2, n3, n4⟩
        rw [hnx] at hext4_bd; dsimp only at hext4_bd ⊢
        have h4 := hext4_bd.2.2.2.2.1; have hge4 := hext4_bd.2.2.2.2.2.2.2.2.2.2.2.2.2; have hax4 := hv.1
        rw [← hcy, ← htky] at h4; unfold dpF at hl2 hfeq h4; omega
      have hny3 : (extendArm3 r.ay0 r.ay1 r.ay2 r.ay3 r.yl0 r.yl1 r.yl2 c.val).2.2.2 = 3 := by
        rcases hny : extendArm3 r.ay0 r.ay1 r.ay2 r.ay3 r.yl0 r.yl1 r.yl2 c.val with ⟨n0, n1, n2, n3⟩
        rw [hny] at hext3_bd; dsimp only at hext3_bd ⊢
        have h3 := hext3_bd.2.2.2.1; have hge3 := hext3_bd.2.2.2.2.2.2.2.2.2.2; have hay3 := hv.2.2.2.2.2.2.2.2.2.1
        rw [← hcx, ← htkx] at h3; unfold dpF at hl1 hfeq h3; omega
      set r' := rawStep r 2 c.val
      rcases hnx_m : extendArm4 (rawAx0' r) r.ax1 r.ax2 r.ax3 r.ax4 r.xl0 r.xl1 r.xl2 r.xl3 c.val with ⟨_nx0_m, nx1_m, nx2_m, nx3_m, nx4_m⟩
      rcases hny_m : extendArm3 r.ay0 r.ay1 r.ay2 r.ay3 r.yl0 r.yl1 r.yl2 c.val with ⟨_ny0_m, ny1_m, ny2_m, ny3_m⟩
      have hr'_eq : r' = ({
          ax0 := nx1_m - 1, ax1 := nx2_m - 1, ax2 := nx3_m - 1, ax3 := nx4_m - 1, ax4 := 4,
          xl0 := r.xl1, xl1 := r.xl2, xl2 := r.xl3, xl3 := c.val,
          ay0 := ny1_m - 1, ay1 := ny2_m - 1, ay2 := ny3_m - 1, ay3 := 3,
          yl0 := r.yl1, yl1 := r.yl2, yl2 := c.val, vm := 0, um := 0 } : RawState) := by
        dsimp only [r']; rw [rawStep_two]; dsimp only; rw [hnx_m, hny_m]
      have hadm' : Admissible X' Y' (i + 1) (j + 1) r' := by
        rcases hadm with ⟨hv0, hi4, hiL0, hj4, hjL0, hxl0, hxl1, hxl2, hxl3, hyl0, hyl1, hyl2,
          hax0, hax1, hax2, hax3, hay0, hay1, hay2, _, _⟩
        rw [hnx_m] at hext4_bd hnx4; rw [hny_m] at hext3_bd hny3; dsimp only at hext4_bd hext3_bd hnx4 hny3
        rcases hext4_bd with ⟨_he0, he1, he2, he3, he4, _hs01, _hs10, hs12, hs21, hs23, hs32, hs34, hs43, _hge4⟩
        rcases hext3_bd with ⟨_ge0, ge1, ge2, ge3, _gs01, _gs10, gs12, gs21, gs23, gs32, _gge3⟩
        rcases hv0 with ⟨_hax4, _hax3a, _hax3b, _hax2a, _hax2b, _hax1a, _hax1b, _hax0a, _hax0b,
          _hay3, _hay2a, _hay2b, _hay1a, _hay1b, _hay0a, _hay0b, _hxl0v, hxl1v, hxl2v, hxl3v, _hyl0v, hyl1v, hyl2v, _hvmv, _humv⟩
        rw [hr'_eq]; unfold Admissible rawValid; dsimp only
        refine ⟨⟨rfl, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
          rfl, by omega, by omega, by omega, by omega, by omega, by omega,
          hxl1v, hxl2v, hxl3v, c.isLt, hyl1v, hyl2v, c.isLt, by decide, by decide⟩,
          by omega, by omega, by omega, by omega,
          by rw [show i + 1 - 4 = i - 3 by omega]; exact hxl1,
          by rw [show i + 1 - 3 = i - 2 by omega]; exact hxl2,
          by rw [show i + 1 - 2 = i - 1 by omega]; exact hxl3,
          by rw [show i + 1 - 1 = i by omega, hcx],
          by rw [show j + 1 - 3 = j - 2 by omega]; exact hyl1,
          by rw [show j + 1 - 2 = j - 1 by omega]; exact hyl2,
          by rw [show j + 1 - 1 = j by omega, hcy],
          by rw [show i + 1 - 4 = i - 3 by omega, hfeq]; unfold dpF at he1 ⊢; rw [htky, hcy]; omega,
          by rw [show i + 1 - 3 = i - 2 by omega, hfeq]; unfold dpF at he2 ⊢; rw [htky, hcy]; omega,
          by rw [show i + 1 - 2 = i - 1 by omega, hfeq]; unfold dpF at he3 ⊢; rw [htky, hcy]; omega,
          by rw [show i + 1 - 1 = i by omega, hfeq]; unfold dpF at he4 ⊢; rw [htky, hcy]; omega,
          by rw [show j + 1 - 3 = j - 2 by omega, hfeq]; unfold dpF at ge1 ⊢; rw [htkx, hcx]; omega,
          by rw [show j + 1 - 2 = j - 1 by omega, hfeq]; unfold dpF at ge2 ⊢; rw [htkx, hcx]; omega,
          by rw [show j + 1 - 1 = j by omega, hfeq]; unfold dpF at ge3 ⊢; rw [htkx, hcx]; omega,
          fun d hd => by simp at hd, fun d hd => by simp at hd⟩
      have hne_next : rawCode r' ≠ 0 := by
        have hvm0 : r'.vm = 0 := by rw [hr'_eq]
        have hum0' : r'.um = 0 := by rw [hr'_eq]
        have hnu0 : rawNu r' = 0 := by unfold rawNu; simp [hum0']
        have hcf_c : ((rawCf r' >>> c.val) &&& 1) = 0 := by
          have hle4 : (extendArm4 (rawAx0' r') r'.ax1 r'.ax2 r'.ax3 r'.ax4 r'.xl0 r'.xl1 r'.xl2 r'.xl3 c.val).2.2.2.2 ≤ 4 := by
            unfold extendArm4
            have hr'ax3 : r'.ax3 = nx4_m - 1 := by rw [hr'_eq]
            have hr'xl3 : r'.xl3 = c.val := by rw [hr'_eq]
            rw [hnx_m] at hnx4; dsimp only at hnx4
            rw [hr'ax3, hr'xl3]; simp only [beq_self_eq_true, ↓reduceIte]; omega
          unfold rawCf extBlocked4
          exact bit4_mask_zero (fun k : Fin 4 => 4 < (extendArm4 (rawAx0' r') r'.ax1 r'.ax2 r'.ax3 r'.ax4 r'.xl0 r'.xl1 r'.xl2 r'.xl3 k.val).2.2.2.2) c (by omega)
        have hrf_c : ((rawRf r' >>> c.val) &&& 1) = 0 := by
          have hle3 : (extendArm3 r'.ay0 r'.ay1 r'.ay2 r'.ay3 r'.yl0 r'.yl1 r'.yl2 c.val).2.2.2 ≤ 3 := by
            unfold extendArm3
            have hr'ay2 : r'.ay2 = ny3_m - 1 := by rw [hr'_eq]
            have hr'yl2 : r'.yl2 = c.val := by rw [hr'_eq]
            rw [hny_m] at hny3; dsimp only at hny3
            rw [hr'ay2, hr'yl2]; simp only [beq_self_eq_true, ↓reduceIte]; omega
          unfold rawRf extBlocked3
          exact bit4_mask_zero (fun k : Fin 4 => 3 < (extendArm3 r'.ay0 r'.ay1 r'.ay2 r'.ay3 r'.yl0 r'.yl1 r'.yl2 k.val).2.2.2) c (by omega)
        have hnv_c : ((rawNv r' >>> c.val) &&& 1) = 0 := by
          unfold rawNv; rw [hvm0, Nat.zero_or]; exact hrf_c
        have htot_c : (((rawNv r' ||| rawNu r' ||| rawCf r') >>> c.val) &&& 1) = 0 := by
          rw [hnu0, Nat.or_zero, Nat.shiftRight_or_distrib, Nat.and_or_distrib_right, hnv_c, hcf_c]; rfl
        have hne15 : ((rawNv r' ||| rawNu r' ||| rawCf r') &&& 15) ≠ 15 := by
          intro h15
          have hbit1 : ((((rawNv r' ||| rawNu r' ||| rawCf r') &&& 15) >>> c.val) &&& 1) = ((15 >>> c.val) &&& 1) := by rw [h15]
          rw [Nat.shiftRight_and_distrib] at hbit1
          have h15c : ((15 >>> c.val) &&& 1) = 1 := by fin_cases c <;> decide
          have : ((((rawNv r' ||| rawNu r' ||| rawCf r') >>> c.val) &&& (15 >>> c.val)) &&& 1) = 0 := by
            have hcomm : (((rawNv r' ||| rawNu r' ||| rawCf r') >>> c.val) &&& (15 >>> c.val)) &&& 1 =
                (((rawNv r' ||| rawNu r' ||| rawCf r') >>> c.val) &&& 1) &&& (15 >>> c.val) := by
              apply Nat.eq_of_testBit_eq; intro k; simp only [Nat.testBit_and]; exact Bool.and_right_comm _ _ _
            rw [hcomm, htot_c]; simp
          omega
        exact rawCode_ne_zero_of_ne15 r' hne15
      have hstep_eq := hstep_bridge.2.2 rfl hbit0 hnx4 hny3
      rw [hcode] at hstep_eq
      have hst_ne : (stepState (stateCode u) ed.1.val ed.2.val).1 ≠ 0 := by
        change (stepState (stateCode u) 2 (π c).val).1 ≠ 0; rw [hstep_eq]; exact hne_next
      obtain ⟨hu', hcode'⟩ := hcw hst_ne
      change stateCode (edgeNextState u ed) = (stepState (stateCode u) 2 (π c).val).1 at hcode'
      rw [hstep_eq] at hcode'; dsimp only at hcode'
      obtain ⟨p_rest, uEnd, hlen, hpx, hpy, hrepX, hrepY, huEnd, hpw⟩ :=
        ih (i + 1) (j + 1) ie je false r' (edgeNextState u ed) hrest hadm' (fun _ => rfl) hu' hcode'.symm hrest_lm
      have hbounds : i < ie ∧ ie ≤ X'.length ∧ j < je ∧ je ≤ Y'.length := by
        have hgo : ∀ (ms : List (Fin 3 × Fin 4)) (ii jj : ℕ) (d : Bool), ValidForward X' Y' ii jj ie je d ms →
            ii ≤ X'.length → jj ≤ Y'.length → ii ≤ ie ∧ ie ≤ X'.length ∧ jj ≤ je ∧ je ≤ Y'.length := by
          intro ms; induction ms with
          | nil => intro _ _ _ ⟨h1, h2⟩ hx hy; omega
          | cons x xs ihx =>
            intro ii jj d hvf0 hx hy; rcases x with ⟨mm, _⟩
            fin_cases mm
            · rcases hvf0 with ⟨h1, _, _, hr⟩; have := ihx _ _ _ hr (by omega) hy; omega
            · rcases hvf0 with ⟨_, h1, _, _, _, hr⟩; have := ihx _ _ _ hr hx (by omega); omega
            · rcases hvf0 with ⟨h1, h2, _, _, _, _, _, hr⟩; have := ihx _ _ _ hr (by omega) (by omega); omega
        have := hgo _ _ _ _ hrest (by omega) (by omega); omega
      refine ⟨ed :: p_rest, uEnd, by simp [hlen], by simp [pathXLen, hpx, ed]; omega, by simp [pathYLen, hpy, ed]; omega, ?_, ?_, huEnd, ?_⟩
      · simp only [replayRaw, ed, π, Equiv.symm_apply_apply]
        change c :: (replayRaw r' p_rest).1 = _
        rw [hrepX, hdrop_step X' i ie hbounds.1 hbounds.2.1, hcx]
      · simp only [replayRaw, ed, π, Equiv.symm_apply_apply]
        change c :: (replayRaw r' p_rest).2 = _
        rw [hrepY, hdrop_step Y' j je hbounds.2.2.1 hbounds.2.2.2, hcy]
      · have hpw_cons := pathWeightR_cons u ed p_rest hst_ne
        rw [hpw_cons, hpw]
        have hew : edgeWeightR u ed =
            (zR ^ 2 * lamR⁻¹) * lagFactor (getPad X' (i - 2)) (getPad X' (i - 1)) c *
              lagFactor (getPad Y' (j - 2)) (getPad Y' (j - 1)) c := by
          have he1 := edgeWeightR_eq_match u ed (by simp [ed]) _ _ _ hstep_eq hne_next
          rw [he1, hadm.2.2.2.2.2.2.2.1, hadm.2.2.2.2.2.2.2.2.1,
              hadm.2.2.2.2.2.2.2.2.2.2.1, hadm.2.2.2.2.2.2.2.2.2.2.2.1,
              pow_add, pow_add]
          have h1 := hlag_cast (getPad X' (i - 2)) (getPad X' (i - 1)) c
          have h2 := hlag_cast (getPad Y' (j - 2)) (getPad Y' (j - 1)) c
          calc (zR ^ 2 * lamR⁻¹) * (aR ^ (if (getPad X' (i - 1)).val == c.val then 1 else 0) *
                aR ^ (if (getPad Y' (j - 1)).val == c.val then 1 else 0) *
                (bR ^ (if (getPad X' (i - 2)).val == c.val then 1 else 0) *
                 bR ^ (if (getPad Y' (j - 2)).val == c.val then 1 else 0)))
              = (zR ^ 2 * lamR⁻¹) *
                (aR ^ (if (getPad X' (i - 1)).val == c.val then 1 else 0) *
                 bR ^ (if (getPad X' (i - 2)).val == c.val then 1 else 0)) *
                (aR ^ (if (getPad Y' (j - 1)).val == c.val then 1 else 0) *
                 bR ^ (if (getPad Y' (j - 2)).val == c.val then 1 else 0)) := by ring
            _ = _ := by rw [h1, h2]
        rw [hew, hdrop_step X' i ie hbounds.1 hbounds.2.1, hdrop_step Y' j je hbounds.2.2.1 hbounds.2.2.2, hcx, hcy]
        simp only [listLagWeight, countM, ↓reduceIte,
          show i + 1 - 2 = i - 1 by omega, show i + 1 - 1 = i by omega,
          show j + 1 - 2 = j - 1 by omega, show j + 1 - 1 = j by omega, hcx, hcy]
        have hexp : ie - i + (je - j) = (ie - (i + 1) + (je - (j + 1))) + 2 := by omega
        rw [hexp, pow_add zR, pow_add lamR⁻¹ 1 (countM rest), pow_one]; ring


private lemma dropLeadingSkips_spec {X' Y' : List (Fin 4)} {n : ℕ}
    (hXL : X'.length = n + 4) (hYL : Y'.length = n + 4) :
    ∀ (rev : List (Fin 3 × Fin 4)) (i j : ℕ),
      ValidForward X' Y' 4 4 i j false rev.reverse →
      4 ≤ i → i ≤ X'.length → 4 ≤ j → j ≤ Y'.length →
      let trunc := (dropLeadingSkips rev).reverse
      ∃ ie je : ℕ, 4 ≤ ie ∧ ie ≤ i ∧ 4 ≤ je ∧ je ≤ j ∧
        ValidForward X' Y' 4 4 ie je false trunc ∧
        countM trunc = countM rev.reverse ∧
        (trunc = [] ∨ ∃ c', trunc.getLast? = some (2, c')) := by
  intro rev
  induction rev with
  | nil =>
    intro i j hvf hi4 _ hj4 _
    rcases hvf with ⟨rfl, rfl⟩
    exact ⟨4, 4, le_refl 4, le_refl 4, le_refl 4, le_refl 4, ⟨rfl, rfl⟩, rfl, Or.inl rfl⟩
  | cons hd tl ih =>
    intro i j hvf hi4 hiL hj4 hjL
    rcases hd with ⟨m, c⟩
    by_cases hm2 : m.val = 2
    · have hm_eq : m = 2 := Fin.ext hm2
      subst hm_eq
      refine ⟨i, j, hi4, le_refl i, hj4, le_refl j, ?_, rfl, Or.inr ⟨c, ?_⟩⟩
      · simpa [dropLeadingSkips] using hvf
      · simp [dropLeadingSkips]
    ·
      have hcount_app : ∀ a b, countM (a ++ b) = countM a + countM b := by
        intro a b; induction a with | nil => simp [countM] | cons x xs iha => simp [countM, iha]; omega
      have hsplit : ∀ (p : List (Fin 3 × Fin 4)) (ii jj : ℕ) (d : Bool),
          ValidForward X' Y' ii jj i j d (p ++ [(m, c)]) →
          ∃ i' j' : ℕ, i' ≤ i ∧ j' ≤ j ∧ ValidForward X' Y' ii jj i' j' d p ∧
            (m.val = 0 → i' + 1 = i ∧ j' = j) ∧ (m.val = 1 → i' = i ∧ j' + 1 = j) := by
        intro p
        induction p with
        | nil =>
          intro ii jj d h
          fin_cases m
          · rcases h with ⟨_, _, _, rfl, rfl⟩
            exact ⟨ii, jj, by omega, le_refl _, ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩, fun h => by simp at h⟩
          · rcases h with ⟨_, _, _, _, _, rfl, rfl⟩
            exact ⟨ii, jj, le_refl _, by omega, ⟨rfl, rfl⟩, fun h => by simp at h, fun _ => ⟨rfl, rfl⟩⟩
          · exact absurd rfl hm2
        | cons x xs ihp =>
          intro ii jj d h
          rcases x with ⟨mm, cc⟩
          fin_cases mm
          · rcases h with ⟨h1, h2, h3, hr⟩
            obtain ⟨i', j', hi', hj', hvr, hm0, hm1⟩ := ihp (ii + 1) jj true hr
            exact ⟨i', j', hi', hj', ⟨h1, h2, h3, hvr⟩, hm0, hm1⟩
          · rcases h with ⟨h1, h2, h3, h4, h5, hr⟩
            obtain ⟨i', j', hi', hj', hvr, hm0, hm1⟩ := ihp ii (jj + 1) false hr
            exact ⟨i', j', hi', hj', ⟨h1, h2, h3, h4, h5, hvr⟩, hm0, hm1⟩
          · rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, hr⟩
            obtain ⟨i', j', hi', hj', hvr, hm0, hm1⟩ := ihp (ii + 1) (jj + 1) false hr
            exact ⟨i', j', hi', hj', ⟨h1, h2, h3, h4, h5, h6, h7, hvr⟩, hm0, hm1⟩
      rw [List.reverse_cons] at hvf
      obtain ⟨i', j', hi'le, hj'le, hvf', _, _⟩ := hsplit tl.reverse 4 4 false hvf
      have hi'4 : 4 ≤ i' ∧ 4 ≤ j' := by
        have hgo : ∀ (ms : List (Fin 3 × Fin 4)) (ii jj : ℕ) (d : Bool), ValidForward X' Y' ii jj i' j' d ms → ii ≤ i' ∧ jj ≤ j' := by
          intro ms; induction ms with
          | nil => intro _ _ _ ⟨h1, h2⟩; omega
          | cons x xs ihx =>
            intro ii jj d h0; rcases x with ⟨mm, _⟩
            fin_cases mm
            · rcases h0 with ⟨_, _, _, hr⟩; have := ihx _ _ _ hr; omega
            · rcases h0 with ⟨_, _, _, _, _, hr⟩; have := ihx _ _ _ hr; omega
            · rcases h0 with ⟨_, _, _, _, _, _, _, hr⟩; have := ihx _ _ _ hr; omega
        exact hgo _ _ _ _ hvf'
      obtain ⟨ie, je, hie4, hiele, hje4, hjele, hvf_t, hcm_t, hlast_t⟩ :=
        ih i' j' hvf' hi'4.1 (by omega) hi'4.2 (by omega)
      refine ⟨ie, je, hie4, by omega, hje4, by omega, ?_, ?_, ?_⟩
      · simpa [dropLeadingSkips, hm2] using hvf_t
      · simp only [dropLeadingSkips, hm2, ↓reduceIte, List.reverse_cons, hcount_app, countM, add_zero]
        exact hcm_t
      · simpa [dropLeadingSkips, hm2] using hlast_t

theorem covering_ineq (n : ℕ) (_hn : 1 ≤ n) :
    ∑ x : Fin n → Fin 4, ∑ y : Fin n → Fin 4,
      zR ^ (2 * n) * (lamR⁻¹) ^ (lcsLen (List.ofFn x) (List.ofFn y)) * wordWeight x * wordWeight y ≤
    ((2 * n + 1 : ℕ) : ℝ) * ((stateV 0 : ℝ) / (minStateV : ℝ)) := by
  let σ := Σ (L : Fin (2 * n + 1)), Σ (p : Fin L.val → Fin 3 × Fin 4),
    (Fin (n - pathXLen (List.ofFn p)) → Fin 4) × (Fin (n - pathYLen (List.ofFn p)) → Fin 4)
  have hwit : ∀ pair : (Fin n → Fin 4) × (Fin n → Fin 4),
      ∃ q : σ,
        (replayRaw rootRaw (List.ofFn q.2.1)).1 ++ List.ofFn q.2.2.1 = List.ofFn pair.1 ∧
        (replayRaw rootRaw (List.ofFn q.2.1)).2 ++ List.ofFn q.2.2.2 = List.ofFn pair.2 ∧
        zR ^ (2 * n) * (lamR⁻¹) ^ (lcsLen (List.ofFn pair.1) (List.ofFn pair.2)) *
          wordWeight pair.1 * wordWeight pair.2 =
        pathWeightR 0 q.2.1 *
          (zR ^ (n - pathXLen (List.ofFn q.2.1)) *
            listLagWeight
              (match (replayRaw rootRaw (List.ofFn q.2.1)).1.reverse with | [] => 0 | [_] => 0 | _ :: x2 :: _ => x2)
              (match (replayRaw rootRaw (List.ofFn q.2.1)).1.reverse with | [] => 0 | x1 :: _ => x1)
              (List.ofFn q.2.2.1)) *
          (zR ^ (n - pathYLen (List.ofFn q.2.1)) *
            listLagWeight
              (match (replayRaw rootRaw (List.ofFn q.2.1)).2.reverse with | [] => 0 | [_] => 0 | _ :: y2 :: _ => y2)
              (match (replayRaw rootRaw (List.ofFn q.2.1)).2.reverse with | [] => 0 | y1 :: _ => y1)
              (List.ofFn q.2.2.2)) := by
    intro ⟨x, y⟩
    set X' : List (Fin 4) := [0, 0, 0, 0] ++ List.ofFn x
    set Y' : List (Fin 4) := [0, 0, 0, 0] ++ List.ofFn y
    have hXL : X'.length = n + 4 := by simp [X']
    have hYL : Y'.length = n + 4 := by simp [Y']
    have hX0 : X'.take 4 = [0, 0, 0, 0] := by simp [X']
    have hY0 : Y'.take 4 = [0, 0, 0, 0] := by simp [Y']
    obtain ⟨hvf_full, hcm_full, _, _, _, _⟩ :=
      backtrack_valid_aux X' Y' hX0 hY0 (by omega) (by omega) (2 * n + 8) (n + 4) (n + 4) (by omega) (by omega) (by omega) (by omega) (by omega)
    obtain ⟨ie, je, hie4, hiele, hje4, hjele, hvf_t, hcm_t, hlast_t⟩ :=
      dropLeadingSkips_spec hXL hYL (canonBacktrackRev X' Y' (n + 4) (n + 4)) (n + 4) (n + 4) hvf_full (by omega) (by omega) (by omega) (by omega)
    have hadm0 : Admissible X' Y' 4 4 rootRaw := by
      have hdp44 : dpF X' Y' 4 4 = 4 := by
        unfold dpF; rw [hX0, hY0]; simp [lcsLen]
      have hdpk4 : ∀ k, k ≤ 4 → dpF X' Y' k 4 = k := by
        intro k hk; unfold dpF; rw [hY0]
        have htk : X'.take k = List.replicate k (0 : Fin 4) := by
          have : X'.take k = (X'.take 4).take k := by rw [List.take_take, min_eq_left hk]
          rw [this, hX0]; interval_cases k <;> rfl
        rw [htk]; interval_cases k <;> simp [lcsLen]
      have hdp4k : ∀ k, k ≤ 4 → dpF X' Y' 4 k = k := by
        intro k hk; unfold dpF; rw [hX0]
        have htk : Y'.take k = List.replicate k (0 : Fin 4) := by
          have : Y'.take k = (Y'.take 4).take k := by rw [List.take_take, min_eq_left hk]
          rw [this, hY0]; interval_cases k <;> rfl
        rw [htk]; interval_cases k <;> simp [lcsLen]
      have hgetX : ∀ k < 4, getPad X' k = 0 := by
        intro k hk; unfold getPad; simp [X']; interval_cases k <;> rfl
      have hgetY : ∀ k < 4, getPad Y' k = 0 := by
        intro k hk; unfold getPad; simp [Y']; interval_cases k <;> rfl
      refine ⟨rootRaw_valid, le_refl 4, by omega, le_refl 4, by omega,
        by simp [rootRaw, hgetX], by simp [rootRaw, hgetX], by simp [rootRaw, hgetX], by simp [rootRaw, hgetX],
        by simp [rootRaw, hgetY], by simp [rootRaw, hgetY], by simp [rootRaw, hgetY],
        by simp [rootRaw, hdp44, hdpk4 0 (by omega)],
        by simp [rootRaw, hdp44, hdpk4 1 (by omega)],
        by simp [rootRaw, hdp44, hdpk4 2 (by omega)],
        by simp [rootRaw, hdp44, hdpk4 3 (by omega)],
        by simp [rootRaw, hdp44, hdp4k 1 (by omega)],
        by simp [rootRaw, hdp44, hdp4k 2 (by omega)],
        by simp [rootRaw, hdp44, hdp4k 3 (by omega)],
        fun c hc => by simp [rootRaw] at hc, fun c hc => by simp [rootRaw] at hc⟩
    obtain ⟨p, uEnd, hplen, hpx, hpy, hrepX, hrepY, _, hpw⟩ :=
      replay_validForward X' Y' (by omega) (by omega)
        (dropLeadingSkips (canonBacktrackRev X' Y' (n + 4) (n + 4))).reverse 4 4 ie je false rootRaw 0
        hvf_t hadm0 (fun _ => rfl) (by decide) rootRaw_code hlast_t
    have hL_le : p.length < 2 * n + 1 := by
      have hlen_le : ∀ l : List (Fin 3 × Fin 4), l.length ≤ pathXLen l + pathYLen l := by
        intro l; induction l with
        | nil => simp [pathXLen, pathYLen]
        | cons x xs ihl => rcases x with ⟨m, _⟩; fin_cases m <;> simp [pathXLen, pathYLen] <;> omega
      have := hlen_le p; omega
    set L : Fin (2 * n + 1) := ⟨p.length, hL_le⟩
    let pf : Fin L.val → Fin 3 × Fin 4 := fun k => p[k]
    have hpf_eq : List.ofFn pf = p := List.ofFn_getElem
    have hXdrop : X'.drop 4 = List.ofFn x := by simp [X']
    have hYdrop : Y'.drop 4 = List.ofFn y := by simp [Y']
    rw [hXdrop] at hrepX hpw
    rw [hYdrop] at hrepY hpw
    set sx := n - pathXLen (List.ofFn pf)
    set sy := n - pathYLen (List.ofFn pf)
    have hsx_eq : sx = n - (ie - 4) := by dsimp only [sx]; rw [hpf_eq, hpx]
    have hsy_eq : sy = n - (je - 4) := by dsimp only [sy]; rw [hpf_eq, hpy]
    let xsuf : Fin sx → Fin 4 := fun k => x ⟨(ie - 4) + k.val, by omega⟩
    let ysuf : Fin sy → Fin 4 := fun k => y ⟨(je - 4) + k.val, by omega⟩
    have hxsuf_eq : List.ofFn xsuf = (List.ofFn x).drop (ie - 4) := by
      apply List.ext_getElem
      · simp; omega
      · intro k h1 h2; simp [xsuf]
    have hysuf_eq : List.ofFn ysuf = (List.ofFn y).drop (je - 4) := by
      apply List.ext_getElem
      · simp; omega
      · intro k h1 h2; simp [ysuf]
    refine ⟨⟨L, pf, xsuf, ysuf⟩, ?_, ?_, ?_⟩
    · dsimp only; rw [hxsuf_eq, hpf_eq, hrepX, List.take_append_drop]
    · dsimp only; rw [hysuf_eq, hpf_eq, hrepY, List.take_append_drop]
    · dsimp only
      have hcount_eq : countM (dropLeadingSkips (canonBacktrackRev X' Y' (n + 4) (n + 4))).reverse =
          lcsLen (List.ofFn x) (List.ofFn y) := by
        have hdp_end : dpF X' Y' (n + 4) (n + 4) = lcsLen (List.ofFn x) (List.ofFn y) + 4 := by
          unfold dpF
          rw [show X'.take (n + 4) = X' from List.take_of_length_le (by omega),
              show Y'.take (n + 4) = Y' from List.take_of_length_le (by omega)]
          exact lcsLen_prefix_four_zeros 0 (List.ofFn x) (List.ofFn y)
        omega
      rw [hcount_eq] at hpw
      have hgx2 : getPad X' (4 - 2) = 0 := by simp [getPad, X']
      have hgx1 : getPad X' (4 - 1) = 0 := by simp [getPad, X']
      have hgy2 : getPad Y' (4 - 2) = 0 := by simp [getPad, Y']
      have hgy1 : getPad Y' (4 - 1) = 0 := by simp [getPad, Y']
      rw [hgx2, hgx1, hgy2, hgy1] at hpw
      have hwx : wordWeight x =
          listLagWeight 0 0 ((List.ofFn x).take (ie - 4)) *
          listLagWeight
            (match ((List.ofFn x).take (ie - 4)).reverse with | [] => 0 | [_] => 0 | _ :: x2 :: _ => x2)
            (match ((List.ofFn x).take (ie - 4)).reverse with | [] => 0 | x1 :: _ => x1)
            ((List.ofFn x).drop (ie - 4)) := by
        unfold wordWeight
        conv_lhs => rw [← List.take_append_drop (ie - 4) (List.ofFn x)]
        rw [listLagWeight_append]; rfl
      have hwy : wordWeight y =
          listLagWeight 0 0 ((List.ofFn y).take (je - 4)) *
          listLagWeight
            (match ((List.ofFn y).take (je - 4)).reverse with | [] => 0 | [_] => 0 | _ :: y2 :: _ => y2)
            (match ((List.ofFn y).take (je - 4)).reverse with | [] => 0 | y1 :: _ => y1)
            ((List.ofFn y).drop (je - 4)) := by
        unfold wordWeight
        conv_lhs => rw [← List.take_append_drop (je - 4) (List.ofFn y)]
        rw [listLagWeight_append]; rfl
      rw [hxsuf_eq, hysuf_eq, hpf_eq, hrepX, hrepY, hpx, hpy]
      change _ = pathWeightR 0 pf * _ * _
      rw [hpw, hwx, hwy]
      have hz_exp : (ie - 4) + (je - 4) + (n - (ie - 4)) + (n - (je - 4)) = 2 * n := by omega
      have hzp : zR ^ (2 * n) = zR ^ ((ie - 4) + (je - 4)) * zR ^ (n - (ie - 4)) * zR ^ (n - (je - 4)) := by
        rw [← pow_add, ← pow_add, hz_exp]
      rw [hzp]; ring
  choose φ hφX hφY hφW using hwit
  have hφ_inj : Function.Injective φ := by
    intro p1 p2 heq
    have h1 : List.ofFn p1.1 = List.ofFn p2.1 := by rw [← hφX p1, ← hφX p2, heq]
    have h2 : List.ofFn p1.2 = List.ofFn p2.2 := by rw [← hφY p1, ← hφY p2, heq]
    exact Prod.ext (List.ofFn_injective h1) (List.ofFn_injective h2)
  let G : σ → ℝ := fun q =>
    pathWeightR 0 q.2.1 *
      (zR ^ (n - pathXLen (List.ofFn q.2.1)) *
        listLagWeight
          (match (replayRaw rootRaw (List.ofFn q.2.1)).1.reverse with | [] => 0 | [_] => 0 | _ :: x2 :: _ => x2)
          (match (replayRaw rootRaw (List.ofFn q.2.1)).1.reverse with | [] => 0 | x1 :: _ => x1)
          (List.ofFn q.2.2.1)) *
      (zR ^ (n - pathYLen (List.ofFn q.2.1)) *
        listLagWeight
          (match (replayRaw rootRaw (List.ofFn q.2.1)).2.reverse with | [] => 0 | [_] => 0 | _ :: y2 :: _ => y2)
          (match (replayRaw rootRaw (List.ofFn q.2.1)).2.reverse with | [] => 0 | y1 :: _ => y1)
          (List.ofFn q.2.2.2))
  have hG_nn : ∀ q : σ, 0 ≤ G q := fun q => by
    dsimp only [G]
    exact mul_nonneg (mul_nonneg (pathWeightR_nonneg 0 q.2.1)
      (mul_nonneg (pow_nonneg (le_of_lt zR_pos) _) (le_of_lt (listLagWeight_pos _ _ _))))
      (mul_nonneg (pow_nonneg (le_of_lt zR_pos) _) (le_of_lt (listLagWeight_pos _ _ _)))
  rw [← Fintype.sum_prod_type']
  calc
    ∑ pair : (Fin n → Fin 4) × (Fin n → Fin 4),
        zR ^ (2 * n) * (lamR⁻¹) ^ (lcsLen (List.ofFn pair.1) (List.ofFn pair.2)) *
          wordWeight pair.1 * wordWeight pair.2
      = ∑ pair : (Fin n → Fin 4) × (Fin n → Fin 4), G (φ pair) :=
        Finset.sum_congr rfl (fun pair _ => hφW pair)
    _ = ∑ q ∈ Finset.univ.image φ, G q :=
        (Finset.sum_image (fun a _ b _ h => hφ_inj h)).symm
    _ ≤ ∑ q : σ, G q :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun q _ _ => hG_nn q)
    _ = ∑ L : Fin (2 * n + 1), ∑ p : Fin L.val → Fin 3 × Fin 4,
          pathWeightR 0 p *
          (∑ xsuf : Fin (n - pathXLen (List.ofFn p)) → Fin 4,
            zR ^ (n - pathXLen (List.ofFn p)) *
              listLagWeight
                (match (replayRaw rootRaw (List.ofFn p)).1.reverse with | [] => 0 | [_] => 0 | _ :: x2 :: _ => x2)
                (match (replayRaw rootRaw (List.ofFn p)).1.reverse with | [] => 0 | x1 :: _ => x1)
                (List.ofFn xsuf)) *
          (∑ ysuf : Fin (n - pathYLen (List.ofFn p)) → Fin 4,
            zR ^ (n - pathYLen (List.ofFn p)) *
              listLagWeight
                (match (replayRaw rootRaw (List.ofFn p)).2.reverse with | [] => 0 | [_] => 0 | _ :: y2 :: _ => y2)
                (match (replayRaw rootRaw (List.ofFn p)).2.reverse with | [] => 0 | y1 :: _ => y1)
                (List.ofFn ysuf)) := by
        simp only [σ, Fintype.sum_sigma, Fintype.sum_prod_type, G]
        refine Finset.sum_congr rfl (fun L _ => Finset.sum_congr rfl (fun p _ => ?_))
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
    _ ≤ ∑ L : Fin (2 * n + 1), ∑ p : Fin L.val → Fin 3 × Fin 4, pathWeightR 0 p := by
        refine Finset.sum_le_sum (fun L _ => Finset.sum_le_sum (fun p _ => ?_))
        have hs1 := suffix_sum_le_one (n - pathXLen (List.ofFn p))
          (match (replayRaw rootRaw (List.ofFn p)).1.reverse with | [] => 0 | [_] => 0 | _ :: x2 :: _ => x2)
          (match (replayRaw rootRaw (List.ofFn p)).1.reverse with | [] => 0 | x1 :: _ => x1)
        have hs2 := suffix_sum_le_one (n - pathYLen (List.ofFn p))
          (match (replayRaw rootRaw (List.ofFn p)).2.reverse with | [] => 0 | [_] => 0 | _ :: y2 :: _ => y2)
          (match (replayRaw rootRaw (List.ofFn p)).2.reverse with | [] => 0 | y1 :: _ => y1)
        have hs2_nn : (0 : ℝ) ≤ ∑ ysuf : Fin (n - pathYLen (List.ofFn p)) → Fin 4,
            zR ^ (n - pathYLen (List.ofFn p)) *
              listLagWeight
                (match (replayRaw rootRaw (List.ofFn p)).2.reverse with | [] => 0 | [_] => 0 | _ :: y2 :: _ => y2)
                (match (replayRaw rootRaw (List.ofFn p)).2.reverse with | [] => 0 | y1 :: _ => y1)
                (List.ofFn ysuf) :=
          Finset.sum_nonneg (fun _ _ => mul_nonneg (pow_nonneg (le_of_lt zR_pos) _) (le_of_lt (listLagWeight_pos _ _ _)))
        calc pathWeightR 0 p * _ * _
            ≤ pathWeightR 0 p * 1 * _ :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs1 (pathWeightR_nonneg 0 p)) hs2_nn
          _ ≤ pathWeightR 0 p * 1 * 1 :=
              mul_le_mul_of_nonneg_left hs2 (mul_nonneg (pathWeightR_nonneg 0 p) zero_le_one)
          _ = pathWeightR 0 p := by ring
    _ ≤ ∑ _L : Fin (2 * n + 1), ((stateV 0 : ℝ) / (minStateV : ℝ)) :=
        Finset.sum_le_sum (fun L _ => path_sum_le L.val 0 (by decide))
    _ = ((2 * n + 1 : ℕ) : ℝ) * ((stateV 0 : ℝ) / (minStateV : ℝ)) := by
        simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end Chvatal31b
