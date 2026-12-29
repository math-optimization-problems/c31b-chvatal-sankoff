module


@[expose] public section

namespace Chvatal31b

def zNum : Nat := 130
def zDen : Nat := 1000
def aNum : Nat := 116
def aDen : Nat := 100
def bNum : Nat := 106
def bDen : Nat := 100
def lamNum : Nat := 1743422
def lamDen : Nat := 10000000
def boundNum : Nat := 20
def boundDen : Nat := 29
def numStates : Nat := 4640
def minStateV : Nat := 55043
def maxStateV : Nat := 1000000

def extendArm4 (a0 a1 a2 a3 a4 l0 l1 l2 l3 c : Nat) : Nat × Nat × Nat × Nat × Nat :=
  let n0 := a0
  let n1 := if l0 == c then a0 + 1 else Nat.max a1 n0
  let n2 := if l1 == c then a1 + 1 else Nat.max a2 n1
  let n3 := if l2 == c then a2 + 1 else Nat.max a3 n2
  let n4 := if l3 == c then a3 + 1 else Nat.max a4 n3
  (n0, n1, n2, n3, n4)

def extendArm3 (a0 a1 a2 a3 l0 l1 l2 c : Nat) : Nat × Nat × Nat × Nat :=
  let n0 := a0
  let n1 := if l0 == c then a0 + 1 else Nat.max a1 n0
  let n2 := if l1 == c then a1 + 1 else Nat.max a2 n1
  let n3 := if l2 == c then a2 + 1 else Nat.max a3 n2
  (n0, n1, n2, n3)

def extBlocked4 (a0 a1 a2 a3 a4 l0 l1 l2 l3 : Nat) : Nat :=
  let b0 := if 4 < (extendArm4 a0 a1 a2 a3 a4 l0 l1 l2 l3 0).2.2.2.2 then 1 else 0
  let b1 := if 4 < (extendArm4 a0 a1 a2 a3 a4 l0 l1 l2 l3 1).2.2.2.2 then 2 else 0
  let b2 := if 4 < (extendArm4 a0 a1 a2 a3 a4 l0 l1 l2 l3 2).2.2.2.2 then 4 else 0
  let b3 := if 4 < (extendArm4 a0 a1 a2 a3 a4 l0 l1 l2 l3 3).2.2.2.2 then 8 else 0
  b0 ||| b1 ||| b2 ||| b3

def extBlocked3 (a0 a1 a2 a3 l0 l1 l2 : Nat) : Nat :=
  let b0 := if 3 < (extendArm3 a0 a1 a2 a3 l0 l1 l2 0).2.2.2 then 1 else 0
  let b1 := if 3 < (extendArm3 a0 a1 a2 a3 l0 l1 l2 1).2.2.2 then 2 else 0
  let b2 := if 3 < (extendArm3 a0 a1 a2 a3 l0 l1 l2 2).2.2.2 then 4 else 0
  let b3 := if 3 < (extendArm3 a0 a1 a2 a3 l0 l1 l2 3).2.2.2 then 8 else 0
  b0 ||| b1 ||| b2 ||| b3

def mapAssign (st : Nat × Nat × Nat × Nat × Nat) (ch : Nat) :
    (Nat × Nat × Nat × Nat × Nat) × Nat :=
  match ch with
  | 0 =>
    let (m0, m1, m2, m3, nxt) := st
    if m0 < 4 then (st, m0) else ((nxt, m1, m2, m3, nxt + 1), nxt)
  | 1 =>
    let (m0, m1, m2, m3, nxt) := st
    if m1 < 4 then (st, m1) else ((m0, nxt, m2, m3, nxt + 1), nxt)
  | 2 =>
    let (m0, m1, m2, m3, nxt) := st
    if m2 < 4 then (st, m2) else ((m0, m1, nxt, m3, nxt + 1), nxt)
  | 3 =>
    let (m0, m1, m2, m3, nxt) := st
    if m3 < 4 then (st, m3) else ((m0, m1, m2, nxt, nxt + 1), nxt)
  | _ => (st, 4)

def mapMaskBit (st : Nat × Nat × Nat × Nat × Nat) (mask ch acc : Nat) :
    (Nat × Nat × Nat × Nat × Nat) × Nat :=
  if ((mask >>> ch) &&& 1) == 1 then
    let (st', img) := mapAssign st ch
    (st', acc ||| (1 <<< img))
  else (st, acc)

def mapMask (st : Nat × Nat × Nat × Nat × Nat) (mask : Nat) :
    (Nat × Nat × Nat × Nat × Nat) × Nat :=
  let (st, a) := mapMaskBit st mask 0 0
  let (st, a) := mapMaskBit st mask 1 a
  let (st, a) := mapMaskBit st mask 2 a
  mapMaskBit st mask 3 a

def packState (xd0 xd1 xd2 xd3 xl0 xl1 xl2 xl3 yd0 yd1 yd2 yl0 yl1 yl2 vm um : Nat) : Nat :=
  let xd := xd0 + 2 * (xd1 + 2 * (xd2 + 2 * xd3))
  let cxl := xl0 + 5 * (xl1 + 5 * (xl2 + 5 * xl3))
  let yd := yd0 + 2 * (yd1 + 2 * yd2)
  let cyl := yl0 + 5 * (yl1 + 5 * yl2)
  (((((xd * 625 + cxl) * 8 + yd) * 125 + cyl) * 16 + vm) * 16 + um) + 1

def closeAndCanon (ax0 ax1 ax2 ax3 ax4 xl0 xl1 xl2 xl3 : Nat)
    (ay0 ay1 ay2 ay3 yl0 yl1 yl2 vm um : Nat) : Nat :=
  let ax0' := if (ax0 == ax1) && (ax2 == ax1 + 1) then ax1 - 1 else ax0
  let rf := extBlocked3 ay0 ay1 ay2 ay3 yl0 yl1 yl2
  let cf := extBlocked4 ax0' ax1 ax2 ax3 ax4 xl0 xl1 xl2 xl3
  let nv := vm ||| rf
  let nu := if um != 0 then (um ||| cf ||| nv) else 0
  if ((nv ||| nu ||| cf) &&& 15) == 15 then 0
  else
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
    let st0 := (4, 4, 4, 4, 0)
    let (st, cxl0) := mapAssign st0 xl0'
    let (st, cxl1) := mapAssign st xl1'
    let (st, cxl2) := mapAssign st xl2
    let (st, cxl3) := mapAssign st xl3
    let (st, cyl0) := mapAssign st yl0'
    let (st, cyl1) := mapAssign st yl1
    let (st, cyl2) := mapAssign st yl2
    let (st, cvm) := mapMask st nv
    let (_, cum) := mapMask st nu
    packState xd0 xd1 xd2 xd3 cxl0 cxl1 cxl2 cxl3 yd0 yd1 yd2 cyl0 cyl1 cyl2 cvm cum

def rootCode : Nat :=
  closeAndCanon 0 1 2 3 4 0 0 0 0 0 1 2 3 0 0 0 0 0

structure DecodedState where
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
  um : Nat
  veM : Nat
  ucf : Nat

def decodeState (code : Nat) : DecodedState :=
  let raw := code - 1
  let um := raw &&& 15; let raw := raw >>> 4
  let vm := raw &&& 15; let raw := raw >>> 4
  let cyl := raw % 125; let raw := raw / 125
  let yd := raw &&& 7; let raw := raw >>> 3
  let cxl := raw % 625; let xd := raw / 625
  let xd0 := xd &&& 1; let xd1 := (xd >>> 1) &&& 1
  let xd2 := (xd >>> 2) &&& 1; let xd3 := (xd >>> 3) &&& 1
  let xl0 := cxl % 5; let cxl1 := cxl / 5
  let xl1 := cxl1 % 5; let cxl2 := cxl1 / 5
  let xl2 := cxl2 % 5; let xl3 := cxl2 / 5
  let yd0 := yd &&& 1; let yd1 := (yd >>> 1) &&& 1; let yd2 := (yd >>> 2) &&& 1
  let yl0 := cyl % 5; let cyl1 := cyl / 5
  let yl1 := cyl1 % 5; let yl2 := cyl1 / 5
  let ax4 := 4
  let ax3 := ax4 - xd3
  let ax2 := ax3 - xd2
  let ax1 := ax2 - xd1
  let ax0 := ax1 - xd0
  let ay3 := 3
  let ay2 := ay3 - yd2
  let ay1 := ay2 - yd1
  let ay0 := ay1 - yd0
  let rf := extBlocked3 ay0 ay1 ay2 ay3 yl0 yl1 yl2
  let cf := extBlocked4 ax0 ax1 ax2 ax3 ax4 xl0 xl1 xl2 xl3
  { ax0, ax1, ax2, ax3, ax4, xl0, xl1, xl2, xl3,
    ay0, ay1, ay2, ay3, yl0, yl1, yl2,
    um, veM := vm ||| rf, ucf := um ||| cf }

def stepStateDecoded (ds : DecodedState) (mtype c : Nat) : Nat × Nat × Nat :=
  match mtype with
  | 0 =>
    if ((ds.veM >>> c) &&& 1) == 1 then (0, 0, 0)
    else
      let (ny0, ny1, ny2, ny3) := extendArm3 ds.ay0 ds.ay1 ds.ay2 ds.ay3 ds.yl0 ds.yl1 ds.yl2 c
      if ny3 != 3 then (0, 0, 0)
      else
        let nc := closeAndCanon ds.ax1 ds.ax2 ds.ax3 ds.ax4 4 ds.xl1 ds.xl2 ds.xl3 c
          ny0 ny1 ny2 ny3 ds.yl0 ds.yl1 ds.yl2 ds.veM (ds.ucf ||| (1 <<< c))
        let l1 := if ds.xl3 == c then 1 else 0
        let l2 := if ds.xl2 == c then 1 else 0
        (nc, l1, l2)
  | 1 =>
    if ds.um != 0 then (0, 0, 0)
    else
      let (nx0, nx1, nx2, nx3, nx4) :=
        extendArm4 ds.ax0 ds.ax1 ds.ax2 ds.ax3 ds.ax4 ds.xl0 ds.xl1 ds.xl2 ds.xl3 c
      if (nx4 != 4) || (4 ≤ nx3) then (0, 0, 0)
      else
        let nc := closeAndCanon nx0 nx1 nx2 nx3 nx4 ds.xl0 ds.xl1 ds.xl2 ds.xl3
          ds.ay1 ds.ay2 ds.ay3 3 ds.yl1 ds.yl2 c (ds.veM ||| (1 <<< c)) 0
        let l1 := if ds.yl2 == c then 1 else 0
        let l2 := if ds.yl1 == c then 1 else 0
        (nc, l1, l2)
  | _ =>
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
        (nc, l1, l2)

def stepState (code mtype c : Nat) : Nat × Nat × Nat :=
  stepStateDecoded (decodeState code) mtype c

def skipWeight (l1 l2 : Nat) : Nat :=
  (if l1 == 1 then aNum else aDen) * (if l2 == 1 then bNum else bDen)

def matchWeight (l1 l2 : Nat) : Nat :=
  let p1 := match l1 with | 0 => aDen * aDen | 1 => aDen * aNum | _ => aNum * aNum
  let p2 := match l2 with | 0 => bDen * bDen | 1 => bDen * bNum | _ => bNum * bNum
  p1 * p2

def lhsMult : Nat := zDen * zDen * lamNum * (aDen * bDen) * (aDen * bDen)
def skipMult : Nat := zNum * zDen * lamNum * (aDen * bDen)
def matchMult : Nat := zNum * zNum * lamDen

def unpackDst (pack k : Nat) : Nat :=
  (pack >>> (13 * k)) &&& 8191

def accumEdge (codeOf vOf : Nat → Nat) (ds : DecodedState) (pack mtype c : Nat)
    (acc : Bool × Nat × Nat) : Bool × Nat × Nat :=
  let (ok, sSkip, sMatch) := acc
  if !ok then acc
  else
    let (nc, l1, l2) := stepStateDecoded ds mtype c
    if nc == 0 then (true, sSkip, sMatch)
    else
      let dst := unpackDst pack (4 * mtype + c)
      if (dst < numStates) && (codeOf dst == nc) then
        let v := vOf dst
        match mtype with
        | 2 => (true, sSkip, sMatch + matchWeight l1 l2 * v)
        | _ => (true, sSkip + skipWeight l1 l2 * v, sMatch)
      else (false, sSkip, sMatch)

def checkStateCW (codeOf vOf packOf : Nat → Nat) (u : Nat) : Bool :=
  let vu := vOf u
  if (vu < minStateV) || (maxStateV < vu) then false
  else
    let ds := decodeState (codeOf u)
    let pack := packOf u
    let acc := (true, 0, 0)
    let acc := accumEdge codeOf vOf ds pack 0 0 acc
    let acc := accumEdge codeOf vOf ds pack 0 1 acc
    let acc := accumEdge codeOf vOf ds pack 0 2 acc
    let acc := accumEdge codeOf vOf ds pack 0 3 acc
    let acc := accumEdge codeOf vOf ds pack 1 0 acc
    let acc := accumEdge codeOf vOf ds pack 1 1 acc
    let acc := accumEdge codeOf vOf ds pack 1 2 acc
    let acc := accumEdge codeOf vOf ds pack 1 3 acc
    let acc := accumEdge codeOf vOf ds pack 2 0 acc
    let acc := accumEdge codeOf vOf ds pack 2 1 acc
    let acc := accumEdge codeOf vOf ds pack 2 2 acc
    let acc := accumEdge codeOf vOf ds pack 2 3 acc
    let (ok, sSkip, sMatch) := acc
    ok && (skipMult * sSkip + matchMult * sMatch ≤ lhsMult * vu)

def checkRangeCW (codeOf vOf packOf : Nat → Nat) : Nat → Nat → Bool
  | _, 0 => true
  | lo, cnt + 1 => checkStateCW codeOf vOf packOf lo && checkRangeCW codeOf vOf packOf (lo + 1) cnt

theorem checkRangeCW_sound (codeOf vOf packOf : Nat → Nat) :
    ∀ cnt lo, checkRangeCW codeOf vOf packOf lo cnt = true →
      ∀ u, lo ≤ u → u < lo + cnt → checkStateCW codeOf vOf packOf u = true
  | 0, _, _, _, hlo, hhi => by omega
  | cnt + 1, lo, h, u, hlo, hhi => by
    unfold checkRangeCW at h
    cases hc : checkStateCW codeOf vOf packOf lo with
    | false => rw [hc] at h; cases h
    | true =>
      rw [hc] at h
      by_cases heq : u = lo
      · subst heq; exact hc
      · exact checkRangeCW_sound codeOf vOf packOf cnt (lo + 1) h u (by omega) (by omega)

theorem suffix_restoration_ok :
    zNum * (3 * aDen * bDen + aNum * bNum) ≤ zDen * aDen * bDen := by
  decide +kernel

theorem power_endgame_ok :
    (zDen ^ (4 * boundDen)) * ((aDen * bDen) ^ boundDen) * (lamNum ^ (2 * boundNum)) <
      ((4 * zNum) ^ (4 * boundDen)) * ((aNum * bNum) ^ boundDen) * (lamDen ^ (2 * boundNum)) := by
  decide +kernel

end Chvatal31b
