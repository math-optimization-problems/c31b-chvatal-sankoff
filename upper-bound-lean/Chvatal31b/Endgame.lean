module

public import Chvatal31b.AutomatonCore
public import Chvatal31b.StateTables
public import Chvatal31b.EdgeTables
public import Chvatal31b.CWAll
public import Chvatal31b.LcsFekete
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases


@[expose] public section

namespace Chvatal31b

noncomputable def zR : ℝ := (zNum : ℝ) / (zDen : ℝ)
noncomputable def aR : ℝ := (aNum : ℝ) / (aDen : ℝ)
noncomputable def bR : ℝ := (bNum : ℝ) / (bDen : ℝ)
noncomputable def lamR : ℝ := (lamNum : ℝ) / (lamDen : ℝ)

theorem zR_pos : 0 < zR := by unfold zR zNum zDen; norm_num
theorem aR_ge_one : 1 ≤ aR := by unfold aR aNum aDen; norm_num
theorem bR_ge_one : 1 ≤ bR := by unfold bR bNum bDen; norm_num
theorem aR_pos : 0 < aR := lt_of_lt_of_le zero_lt_one aR_ge_one
theorem bR_pos : 0 < bR := lt_of_lt_of_le zero_lt_one bR_ge_one
theorem lamR_pos : 0 < lamR := by unfold lamR lamNum lamDen; norm_num
theorem lamR_lt_one : lamR < 1 := by unfold lamR lamNum lamDen; norm_num

noncomputable def lagFactor (prev2 prev1 c : Fin 4) : ℝ :=
  (if c = prev1 then aR else 1) * (if c = prev2 then bR else 1)

theorem lagFactor_pos (prev2 prev1 c : Fin 4) : 0 < lagFactor prev2 prev1 c := by
  unfold lagFactor
  apply mul_pos <;> split_ifs <;> first | exact aR_pos | exact bR_pos | exact zero_lt_one

noncomputable def listLagWeight : Fin 4 → Fin 4 → List (Fin 4) → ℝ
  | _, _, [] => 1
  | p2, p1, c :: rest => lagFactor p2 p1 c * listLagWeight p1 c rest

theorem listLagWeight_pos (p2 p1 : Fin 4) : ∀ xs : List (Fin 4), 0 < listLagWeight p2 p1 xs
  | [] => zero_lt_one
  | c :: rest => mul_pos (lagFactor_pos p2 p1 c) (listLagWeight_pos p1 c rest)

theorem listLagWeight_append (p2 p1 : Fin 4) :
    ∀ (xs ys : List (Fin 4)),
      listLagWeight p2 p1 (xs ++ ys) =
        listLagWeight p2 p1 xs *
        listLagWeight ((p2 :: p1 :: xs).getLast (by simp) |> fun _ =>
          match xs.reverse with | [] => p2 | [_] => p1 | _ :: x2 :: _ => x2)
          (match xs.reverse with | [] => p1 | x1 :: _ => x1) ys
  | [], ys => by simp [listLagWeight]
  | [a], ys => by simp [listLagWeight]
  | a :: b :: rest, ys => by
    have ih := listLagWeight_append p1 a (b :: rest) ys
    simp only [List.cons_append, listLagWeight] at ih ⊢
    rw [ih, ← mul_assoc]
    congr 1; congr 1
    · cases hrev : rest.reverse with
      | nil =>
        have : rest = [] := List.reverse_eq_nil_iff.mp hrev
        subst this; rfl
      | cons r1 rs =>
        simp only [List.reverse_cons, hrev, List.cons_append]
        cases rs <;> rfl
    · cases hrev : rest.reverse with
      | nil =>
        have : rest = [] := List.reverse_eq_nil_iff.mp hrev
        subst this; rfl
      | cons r1 rs =>
        simp only [List.reverse_cons, hrev, List.cons_append]

noncomputable def wordWeight {n : ℕ} (x : Fin n → Fin 4) : ℝ :=
  listLagWeight 0 0 (List.ofFn x)

theorem wordWeight_pos {n : ℕ} (x : Fin n → Fin 4) : 0 < wordWeight x :=
  listLagWeight_pos 0 0 (List.ofFn x)

def padGet {n : ℕ} (x : Fin n → Fin 4) (k : ℕ) : Fin 4 :=
  if h : 2 ≤ k ∧ k - 2 < n then x ⟨k - 2, h.2⟩ else 0

theorem listLagWeight_ofFn_eq_prod {n : ℕ} (x : Fin n → Fin 4) :
    wordWeight x = ∏ t : Fin n, lagFactor (padGet x t.val) (padGet x (t.val + 1)) (x t) := by
  have haux : ∀ (m : ℕ) (p2 p1 : Fin 4) (f : Fin m → Fin 4),
      listLagWeight p2 p1 (List.ofFn f) =
        ∏ t : Fin m,
          lagFactor
            (if h2 : 2 ≤ t.val then f ⟨t.val - 2, by omega⟩ else if t.val = 1 then p1 else p2)
            (if h1 : 1 ≤ t.val then f ⟨t.val - 1, by omega⟩ else p1)
            (f t) := by
    intro m
    induction m with
    | zero => intro p2 p1 f; simp [listLagWeight]
    | succ k ih =>
      intro p2 p1 f
      rw [List.ofFn_succ, listLagWeight, Fin.prod_univ_succ]
      simp only [Fin.val_zero, show ¬(2 ≤ 0) by decide, show ¬(1 ≤ 0) by decide,
        show (0 : ℕ) ≠ 1 by decide, ↓reduceDIte, ↓reduceIte]
      congr 1
      rw [ih p1 (f 0) (fun i => f i.succ)]
      refine Finset.prod_congr rfl (fun i _ => ?_)
      simp only [Fin.val_succ]
      congr 1
      · by_cases hi : 1 ≤ i.val
        · have h2 : 2 ≤ i.val + 1 := by omega
          have h1 : 2 ≤ i.val ∨ i.val = 1 := by omega
          rcases h1 with hge2 | heq1
          · simp only [h2, hge2, ↓reduceDIte]
            congr 1; ext; simp; omega
          · simp only [heq1, show 2 ≤ 1 + 1 by decide, ↓reduceDIte, show ¬(2 ≤ 1) by decide, ↓reduceIte]
            rfl
        · have hi0 : i.val = 0 := by omega
          simp only [hi0, show ¬(2 ≤ 0) by decide, show ¬(2 ≤ 0 + 1) by decide,
            show (0 : ℕ) ≠ 1 by decide, show (0 : ℕ) + 1 = 1 by decide, ↓reduceDIte, ↓reduceIte]
      · by_cases hi : 1 ≤ i.val
        · simp only [hi, show 1 ≤ i.val + 1 by omega, ↓reduceDIte]
          congr 1; ext; simp; omega
        · have hi0 : i.val = 0 := by omega
          simp only [hi0, show ¬(1 ≤ 0) by decide, show 1 ≤ 0 + 1 by decide, ↓reduceDIte]
          rfl
  unfold wordWeight
  rw [haux n 0 0 x]
  refine Finset.prod_congr rfl (fun t _ => ?_)
  congr 1
  · unfold padGet
    by_cases h2 : 2 ≤ t.val
    · have hlt : t.val - 2 < n := by omega
      simp [h2, hlt]
    · simp only [h2, false_and, ↓reduceDIte]
      split_ifs <;> rfl
  · unfold padGet
    by_cases h1 : 1 ≤ t.val
    · have h2 : 2 ≤ t.val + 1 := by omega
      have hlt : t.val + 1 - 2 < n := by omega
      simp only [h1, h2, hlt, and_self, ↓reduceDIte]
      congr 1
    · have h0 : t.val = 0 := by omega
      simp only [h0, show ¬(1 ≤ 0) by decide, show ¬(2 ≤ 0 + 1) by decide, false_and, ↓reduceDIte]


theorem suffix_one_step_le_one (p2 p1 : Fin 4) :
    ∑ c : Fin 4, zR * lagFactor p2 p1 c ≤ 1 := by
  have hsuf : zR * (3 + aR * bR) ≤ 1 := by
    have hnat : (zNum * (3 * aDen * bDen + aNum * bNum) : ℝ) ≤ (zDen * aDen * bDen : ℝ) := by
      exact_mod_cast suffix_restoration_ok
    unfold zR aR bR
    have hzd : (0 : ℝ) < (zDen : ℝ) := by unfold zDen; norm_num
    have had : (0 : ℝ) < (aDen : ℝ) := by unfold aDen; norm_num
    have hbd : (0 : ℝ) < (bDen : ℝ) := by unfold bDen; norm_num
    rw [div_mul_eq_mul_div, div_le_one hzd]
    have hmul : (zNum : ℝ) * (3 + (aNum : ℝ) / (aDen : ℝ) * ((bNum : ℝ) / (bDen : ℝ))) * ((aDen : ℝ) * (bDen : ℝ)) =
        (zNum : ℝ) * (3 * (aDen : ℝ) * (bDen : ℝ) + (aNum : ℝ) * (bNum : ℝ)) := by
      field_simp [ne_of_gt had, ne_of_gt hbd]
    nlinarith [mul_pos had hbd]
  have hab : 2 + aR + bR ≤ 3 + aR * bR := by nlinarith [aR_ge_one, bR_ge_one]
  rw [← Finset.mul_sum]
  have hsum : ∑ c : Fin 4, lagFactor p2 p1 c ≤ 3 + aR * bR := by
    unfold lagFactor
    fin_cases p2 <;> fin_cases p1 <;>
      (simp only [Fin.sum_univ_four]; simp; linarith [hab])
  exact le_trans (mul_le_mul_of_nonneg_left hsum (le_of_lt zR_pos)) hsuf

theorem suffix_sum_le_one (s : ℕ) :
    ∀ p2 p1 : Fin 4, ∑ suf : Fin s → Fin 4, zR ^ s * listLagWeight p2 p1 (List.ofFn suf) ≤ 1 := by
  induction s with
  | zero =>
    intro p2 p1
    simp [listLagWeight]
  | succ k ih =>
    intro p2 p1
    let e : (Fin (k + 1) → Fin 4) ≃ Fin 4 × (Fin k → Fin 4) :=
      { toFun := fun f => (f 0, fun i => f i.succ)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun f => by funext i; refine Fin.cases rfl (fun _ => rfl) i
        right_inv := fun p => by ext <;> rfl }
    rw [Fintype.sum_equiv e _ (fun p =>
      zR ^ (k + 1) * listLagWeight p2 p1 (List.ofFn (Fin.cons p.1 p.2))) (fun f => by
        simp [e])]
    rw [Fintype.sum_prod_type]
    have hstep : ∀ c : Fin 4,
        ∑ rest : Fin k → Fin 4, zR ^ (k + 1) * listLagWeight p2 p1 (List.ofFn (Fin.cons c rest)) ≤
        zR * lagFactor p2 p1 c := by
      intro c
      have heq : ∀ rest : Fin k → Fin 4,
          zR ^ (k + 1) * listLagWeight p2 p1 (List.ofFn (Fin.cons c rest)) =
          (zR * lagFactor p2 p1 c) * (zR ^ k * listLagWeight p1 c (List.ofFn rest)) := by
        intro rest
        rw [List.ofFn_succ, Fin.cons_zero]
        simp only [Fin.cons_succ, listLagWeight, pow_succ']
        ring
      simp_rw [heq]; rw [← Finset.mul_sum]
      exact le_trans (mul_le_mul_of_nonneg_left (ih p1 c)
        (le_of_lt (mul_pos zR_pos (lagFactor_pos p2 p1 c)))) (by rw [mul_one])
    exact le_trans (Finset.sum_le_sum (fun c _ => hstep c)) (suffix_one_step_le_one p2 p1)


noncomputable def edgeWeightR (u : Nat) (e : Fin 3 × Fin 4) : ℝ :=
  let (nc, l1, l2) := stepState (stateCode u) e.1.val e.2.val
  if nc = 0 then 0
  else
    match e.1.val with
    | 2 => (zR ^ 2 * lamR⁻¹) * (aR ^ l1 * bR ^ l2)
    | _ => zR * (aR ^ l1 * bR ^ l2)

def edgeNextState (u : Nat) (e : Fin 3 × Fin 4) : Nat :=
  unpackDst (edgePack u) (4 * e.1.val + e.2.val)

theorem edgeWeightR_nonneg (u : Nat) (e : Fin 3 × Fin 4) : 0 ≤ edgeWeightR u e := by
  unfold edgeWeightR; dsimp only
  split_ifs
  · exact le_refl 0
  · split <;> positivity [zR_pos, lamR_pos, aR_pos, bR_pos]

private lemma skipWeight_cast (l1 l2 : Nat) (h1 : l1 ≤ 1) (h2 : l2 ≤ 1) :
    ((skipWeight l1 l2 : Nat) : ℝ) / ((aDen * bDen : Nat) : ℝ) = aR ^ l1 * bR ^ l2 := by
  unfold skipWeight aR bR
  have had : (aDen : ℝ) ≠ 0 := by unfold aDen; norm_num
  have hbd : (bDen : ℝ) ≠ 0 := by unfold bDen; norm_num
  interval_cases l1 <;> interval_cases l2 <;>
    (simp only [beq_self_eq_true, show (0 == 1) = false by rfl, Bool.false_eq_true, ↓reduceIte,
      pow_zero, pow_one, mul_one, one_mul, Nat.cast_mul]; field_simp [had, hbd])

private lemma matchWeight_cast (l1 l2 : Nat) (h1 : l1 ≤ 2) (h2 : l2 ≤ 2) :
    ((matchWeight l1 l2 : Nat) : ℝ) / (((aDen * bDen) * (aDen * bDen) : Nat) : ℝ) =
      aR ^ l1 * bR ^ l2 := by
  unfold matchWeight aR bR
  have had : (aDen : ℝ) ≠ 0 := by unfold aDen; norm_num
  have hbd : (bDen : ℝ) ≠ 0 := by unfold bDen; norm_num
  interval_cases l1 <;> interval_cases l2 <;>
    (simp only [pow_zero, pow_one, pow_two, mul_one, one_mul, Nat.cast_mul];
     field_simp [had, hbd])

theorem stepState_lags_bound (code mtype c : Nat) (hm : mtype < 3) :
    let (_, l1, l2) := stepState code mtype c
    (mtype = 2 → l1 ≤ 2 ∧ l2 ≤ 2) ∧ (mtype ≠ 2 → l1 ≤ 1 ∧ l2 ≤ 1) := by
  unfold stepState stepStateDecoded
  cases mtype with
  | zero =>
    dsimp only; refine ⟨fun h => by omega, fun _ => ?_⟩
    by_cases h1 : (((decodeState code).veM >>> c) &&& 1 == 1) = true
    · simp only [h1, ↓reduceIte]; omega
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      split_ifs <;> omega
  | succ k => cases k with
    | zero =>
      dsimp only; refine ⟨fun h => by omega, fun _ => ?_⟩
      by_cases h1 : ((decodeState code).um != 0) = true
      · simp only [h1, ↓reduceIte]; omega
      · simp only [h1, Bool.false_eq_true, ↓reduceIte]
        split_ifs <;> omega
    | succ j => cases j with
      | zero =>
        dsimp only; refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
        by_cases h1 : ((((decodeState code).veM ||| (decodeState code).ucf) >>> c) &&& 1 == 1) = true
        · simp only [h1, ↓reduceIte]; omega
        · simp only [h1, Bool.false_eq_true, ↓reduceIte]
          split_ifs <;> omega
      | succ _ => omega

private lemma accumEdge_ok {codeOf vOf : Nat → Nat} {ds : DecodedState} {pack mtype c : Nat}
    {acc : Bool × Nat × Nat} (h : (accumEdge codeOf vOf ds pack mtype c acc).1 = true) :
    acc.1 = true ∧
    let (nc, l1, l2) := stepStateDecoded ds mtype c
    (nc = 0 ∧ accumEdge codeOf vOf ds pack mtype c acc = (true, acc.2.1, acc.2.2)) ∨
    (nc ≠ 0 ∧
      let dst := unpackDst pack (4 * mtype + c)
      dst < numStates ∧ codeOf dst = nc ∧
      (mtype = 2 → accumEdge codeOf vOf ds pack mtype c acc =
        (true, acc.2.1, acc.2.2 + matchWeight l1 l2 * vOf dst)) ∧
      (mtype ≠ 2 → accumEdge codeOf vOf ds pack mtype c acc =
        (true, acc.2.1 + skipWeight l1 l2 * vOf dst, acc.2.2))) := by
  rcases acc with ⟨ok, sS, sM⟩
  unfold accumEdge at h ⊢
  cases ok with
  | false => simp at h
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h ⊢
    generalize hst : stepStateDecoded ds mtype c = st at h ⊢
    rcases st with ⟨nc, l1, l2⟩
    dsimp only at h ⊢
    by_cases hnc : nc = 0
    · subst hnc
      simp only [beq_self_eq_true, ↓reduceIte] at h ⊢
      exact ⟨trivial, Or.inl ⟨trivial, trivial⟩⟩
    · have hbf : (nc == 0) = false := beq_false_of_ne hnc
      simp only [hbf, Bool.false_eq_true, ↓reduceIte] at h ⊢
      by_cases hdst : (unpackDst pack (4 * mtype + c) < numStates ∧ codeOf (unpackDst pack (4 * mtype + c)) = nc)
      · have hbt : (decide (unpackDst pack (4 * mtype + c) < numStates) && (codeOf (unpackDst pack (4 * mtype + c)) == nc)) = true := by
          simp [hdst.1, hdst.2]
        simp only [hbt, ↓reduceIte] at h ⊢
        refine ⟨trivial, Or.inr ⟨hnc, hdst.1, hdst.2, ?_, ?_⟩⟩
        · intro hm2; subst hm2; rfl
        · intro hm2; cases mtype with
          | zero => rfl
          | succ k => cases k with
            | zero => rfl
            | succ j => cases j with
              | zero => exact absurd rfl hm2
              | succ _ => rfl
      · have hbf2 : (decide (unpackDst pack (4 * mtype + c) < numStates) && (codeOf (unpackDst pack (4 * mtype + c)) == nc)) = false := by
          cases hchk : (decide (unpackDst pack (4 * mtype + c) < numStates) && (codeOf (unpackDst pack (4 * mtype + c)) == nc))
          · rfl
          · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk; exact absurd hchk hdst
        simp only [hbf2, Bool.false_eq_true, ↓reduceIte] at h

theorem cw_state_spec (u : Nat) (hu : u < numStates) :
    minStateV ≤ stateV u ∧ stateV u ≤ maxStateV ∧
    (∀ e : Fin 3 × Fin 4,
      (stepState (stateCode u) e.1.val e.2.val).1 ≠ 0 →
      edgeNextState u e < numStates ∧
      stateCode (edgeNextState u e) = (stepState (stateCode u) e.1.val e.2.val).1) ∧
    ∑ e : Fin 3 × Fin 4, edgeWeightR u e * (stateV (edgeNextState u e) : ℝ) ≤ (stateV u : ℝ) := by
  have hcw := cw_all_states u hu
  unfold checkStateCW at hcw
  dsimp only at hcw
  by_cases hvb : (stateV u < minStateV || maxStateV < stateV u) = true
  · simp [hvb] at hcw
  · simp only [hvb, Bool.false_eq_true, ↓reduceIte] at hcw
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt] at hvb
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcw
    rcases hcw with ⟨hok12, hineq⟩
    set ds := decodeState (stateCode u)
    set pk := edgePack u
    set a0 : Bool × Nat × Nat := (true, 0, 0)
    set a1 := accumEdge stateCode stateV ds pk 0 0 a0 with ha1
    set a2 := accumEdge stateCode stateV ds pk 0 1 a1 with ha2
    set a3 := accumEdge stateCode stateV ds pk 0 2 a2 with ha3
    set a4 := accumEdge stateCode stateV ds pk 0 3 a3 with ha4
    set a5 := accumEdge stateCode stateV ds pk 1 0 a4 with ha5
    set a6 := accumEdge stateCode stateV ds pk 1 1 a5 with ha6
    set a7 := accumEdge stateCode stateV ds pk 1 2 a6 with ha7
    set a8 := accumEdge stateCode stateV ds pk 1 3 a7 with ha8
    set a9 := accumEdge stateCode stateV ds pk 2 0 a8 with ha9
    set a10 := accumEdge stateCode stateV ds pk 2 1 a9 with ha10
    set a11 := accumEdge stateCode stateV ds pk 2 2 a10 with ha11
    set a12 := accumEdge stateCode stateV ds pk 2 3 a11 with ha12
    obtain ⟨hok11, hs12⟩ := accumEdge_ok hok12
    obtain ⟨hok10, hs11⟩ := accumEdge_ok hok11
    obtain ⟨hok9, hs10⟩ := accumEdge_ok hok10
    obtain ⟨hok8, hs9⟩ := accumEdge_ok hok9
    obtain ⟨hok7, hs8⟩ := accumEdge_ok hok8
    obtain ⟨hok6, hs7⟩ := accumEdge_ok hok7
    obtain ⟨hok5, hs6⟩ := accumEdge_ok hok6
    obtain ⟨hok4, hs5⟩ := accumEdge_ok hok5
    obtain ⟨hok3, hs4⟩ := accumEdge_ok hok4
    obtain ⟨hok2, hs3⟩ := accumEdge_ok hok3
    obtain ⟨hok1, hs2⟩ := accumEdge_ok hok2
    obtain ⟨_, hs1⟩ := accumEdge_ok hok1
    have hcontrib : ∀ (m : Fin 3) (c : Fin 4) (acc next : Bool × Nat × Nat),
        next = accumEdge stateCode stateV ds pk m.val c.val acc →
        (let (nc, l1, l2) := stepStateDecoded ds m.val c.val;
          (nc = 0 ∧ accumEdge stateCode stateV ds pk m.val c.val acc = (true, acc.2.1, acc.2.2)) ∨
          (nc ≠ 0 ∧
            let dst := unpackDst pk (4 * m.val + c.val);
            dst < numStates ∧ stateCode dst = nc ∧
            (m.val = 2 → accumEdge stateCode stateV ds pk m.val c.val acc =
              (true, acc.2.1, acc.2.2 + matchWeight l1 l2 * stateV dst)) ∧
            (m.val ≠ 2 → accumEdge stateCode stateV ds pk m.val c.val acc =
              (true, acc.2.1 + skipWeight l1 l2 * stateV dst, acc.2.2)))) →
        (((skipMult * next.2.1 + matchMult * next.2.2 : Nat) : ℝ) -
         ((skipMult * acc.2.1 + matchMult * acc.2.2 : Nat) : ℝ)) / (lhsMult : ℝ) =
        edgeWeightR u (m, c) * (stateV (edgeNextState u (m, c)) : ℝ) ∧
        ((stepState (stateCode u) m.val c.val).1 ≠ 0 →
          edgeNextState u (m, c) < numStates ∧
          stateCode (edgeNextState u (m, c)) = (stepState (stateCode u) m.val c.val).1) := by
      intro m c acc next hnext_eq hs
      subst hnext_eq
      have hst_eq : stepState (stateCode u) m.val c.val = stepStateDecoded ds m.val c.val := rfl
      have hlb := stepState_lags_bound (stateCode u) m.val c.val m.isLt
      rw [hst_eq] at hlb ⊢
      rcases hst : stepStateDecoded ds m.val c.val with ⟨nc, l1, l2⟩
      rw [hst] at hs hlb
      dsimp only at hs hlb
      rcases hs with ⟨rfl, hnext⟩ | ⟨hnc, hdst_lt, hdst_code, hm2, hnm2⟩
      · refine ⟨?_, fun h => absurd rfl h⟩
        rw [hnext]
        simp [edgeWeightR, hst_eq, hst]
      · refine ⟨?_, fun _ => ⟨hdst_lt, hdst_code⟩⟩
        have hlhs_pos : (0 : ℝ) < (lhsMult : ℝ) := by unfold lhsMult zDen lamNum aDen bDen; norm_num
        have hzd : (zDen : ℝ) ≠ 0 := by unfold zDen; norm_num
        have hln : (lamNum : ℝ) ≠ 0 := by unfold lamNum; norm_num
        have hld : (lamDen : ℝ) ≠ 0 := by unfold lamDen; norm_num
        have had : (aDen : ℝ) ≠ 0 := by unfold aDen; norm_num
        have hbd : (bDen : ℝ) ≠ 0 := by unfold bDen; norm_num
        by_cases hm : m.val = 2
        · rw [hm2 hm]; dsimp only
          have hwt := matchWeight_cast l1 l2 (hlb.1 hm).1 (hlb.1 hm).2
          unfold edgeWeightR edgeNextState
          rw [hst_eq, hst]; simp only [hnc, ↓reduceIte, hm]
          push_cast [lhsMult, skipMult, matchMult]
          unfold zR lamR
          rw [← hwt]
          push_cast
          field_simp [hzd, hln, hld, had, hbd]
          ring
        · rw [hnm2 hm]; dsimp only
          have hwt := skipWeight_cast l1 l2 (hlb.2 hm).1 (hlb.2 hm).2
          unfold edgeWeightR edgeNextState; dsimp only
          rw [hst_eq, hst]; simp only [hnc, ↓reduceIte]
          push_cast [lhsMult, skipMult, matchMult]
          unfold zR
          rw [← hwt]
          push_cast
          field_simp [hzd, hln, had, hbd]
          ring
    obtain ⟨hc1, hd1⟩ := hcontrib 0 0 a0 a1 ha1 hs1
    obtain ⟨hc2, hd2⟩ := hcontrib 0 1 a1 a2 ha2 hs2
    obtain ⟨hc3, hd3⟩ := hcontrib 0 2 a2 a3 ha3 hs3
    obtain ⟨hc4, hd4⟩ := hcontrib 0 3 a3 a4 ha4 hs4
    obtain ⟨hc5, hd5⟩ := hcontrib 1 0 a4 a5 ha5 hs5
    obtain ⟨hc6, hd6⟩ := hcontrib 1 1 a5 a6 ha6 hs6
    obtain ⟨hc7, hd7⟩ := hcontrib 1 2 a6 a7 ha7 hs7
    obtain ⟨hc8, hd8⟩ := hcontrib 1 3 a7 a8 ha8 hs8
    obtain ⟨hc9, hd9⟩ := hcontrib 2 0 a8 a9 ha9 hs9
    obtain ⟨hc10, hd10⟩ := hcontrib 2 1 a9 a10 ha10 hs10
    obtain ⟨hc11, hd11⟩ := hcontrib 2 2 a10 a11 ha11 hs11
    obtain ⟨hc12, hd12⟩ := hcontrib 2 3 a11 a12 ha12 hs12
    refine ⟨hvb.1, hvb.2, ?_, ?_⟩
    · rintro ⟨m, c⟩ hne
      fin_cases m <;> fin_cases c
      · exact hd1 hne
      · exact hd2 hne
      · exact hd3 hne
      · exact hd4 hne
      · exact hd5 hne
      · exact hd6 hne
      · exact hd7 hne
      · exact hd8 hne
      · exact hd9 hne
      · exact hd10 hne
      · exact hd11 hne
      · exact hd12 hne
    · rw [Fintype.sum_prod_type]
      simp only [Fin.sum_univ_three, Fin.sum_univ_four]
      rw [← hc1, ← hc2, ← hc3, ← hc4, ← hc5, ← hc6, ← hc7, ← hc8, ← hc9, ← hc10, ← hc11, ← hc12]
      calc _ = ((skipMult * a12.2.1 + matchMult * a12.2.2 : Nat) : ℝ) / (lhsMult : ℝ) := by
            have ha0 : a0.2.1 = 0 ∧ a0.2.2 = 0 := ⟨rfl, rfl⟩
            rw [ha0.1, ha0.2]; simp only [mul_zero, add_zero, Nat.cast_zero, sub_zero]; push_cast; ring
        _ ≤ (stateV u : ℝ) := by
            have hlhs_pos : (0 : ℝ) < (lhsMult : ℝ) := by unfold lhsMult zDen lamNum aDen bDen; norm_num
            rw [div_le_iff₀ hlhs_pos]
            have hR : ((skipMult * a12.2.1 + matchMult * a12.2.2 : Nat) : ℝ) ≤ (stateV u : ℝ) * (lhsMult : ℝ) := by
              rw [← Nat.cast_mul, mul_comm (stateV u)]
              exact_mod_cast hineq
            exact hR

noncomputable def pathWeightR : ∀ {L : ℕ}, Nat → (Fin L → Fin 3 × Fin 4) → ℝ
  | 0, _, _ => 1
  | _ + 1, u, p =>
      let e := p 0
      if (stepState (stateCode u) e.1.val e.2.val).1 = 0 then 0
      else edgeWeightR u e * pathWeightR (edgeNextState u e) (fun i => p i.succ)

def pathEndState : ∀ {L : ℕ}, Nat → (Fin L → Fin 3 × Fin 4) → Nat
  | 0, u, _ => u
  | _ + 1, u, p => pathEndState (edgeNextState u (p 0)) (fun i => p i.succ)

theorem pathWeightR_nonneg : ∀ {L : ℕ} (u : Nat) (p : Fin L → Fin 3 × Fin 4), 0 ≤ pathWeightR u p
  | 0, _, _ => zero_le_one
  | _ + 1, u, p => by
    unfold pathWeightR; dsimp only
    split_ifs
    · exact le_refl 0
    · exact mul_nonneg (edgeWeightR_nonneg u (p 0)) (pathWeightR_nonneg _ _)

theorem path_sum_V_le : ∀ (L : ℕ) (u : Nat), u < numStates →
    ∑ p : Fin L → Fin 3 × Fin 4, pathWeightR u p * (stateV (pathEndState u p) : ℝ) ≤ (stateV u : ℝ)
  | 0, u, _ => by
    simp [pathWeightR, pathEndState]
  | k + 1, u, hu => by
    let e : (Fin (k + 1) → Fin 3 × Fin 4) ≃ (Fin 3 × Fin 4) × (Fin k → Fin 3 × Fin 4) :=
      { toFun := fun p => (p 0, fun i => p i.succ)
        invFun := fun q => Fin.cons q.1 q.2
        left_inv := fun p => by funext i; refine Fin.cases rfl (fun _ => rfl) i
        right_inv := fun q => by ext <;> rfl }
    rw [Fintype.sum_equiv e _ (fun q =>
      pathWeightR u (Fin.cons q.1 q.2) * (stateV (pathEndState u (Fin.cons q.1 q.2)) : ℝ))
      (fun p => by
        change pathWeightR u p * (stateV (pathEndState u p) : ℝ) =
          pathWeightR u (Fin.cons (p 0) (fun i => p i.succ)) *
            (stateV (pathEndState u (Fin.cons (p 0) (fun i => p i.succ))) : ℝ)
        have hp : Fin.cons (p 0) (fun i => p i.succ) = p := e.left_inv p
        rw [hp])]
    rw [Fintype.sum_prod_type]
    have hstep := cw_state_spec u hu
    have hinner : ∀ ed : Fin 3 × Fin 4,
        ∑ rest : Fin k → Fin 3 × Fin 4,
          pathWeightR u (Fin.cons ed rest) * (stateV (pathEndState u (Fin.cons ed rest)) : ℝ) ≤
        edgeWeightR u ed * (stateV (edgeNextState u ed) : ℝ) := by
      intro ed
      by_cases hdead : (stepState (stateCode u) ed.1.val ed.2.val).1 = 0
      · have h0 : ∀ rest : Fin k → Fin 3 × Fin 4, pathWeightR u (Fin.cons ed rest) = 0 := by
          intro rest; simp [pathWeightR, hdead]
        simp only [h0, zero_mul, Finset.sum_const_zero]
        exact mul_nonneg (edgeWeightR_nonneg u ed) (Nat.cast_nonneg _)
      · have hnext_lt : edgeNextState u ed < numStates := (hstep.2.2.1 ed hdead).1
        have hfac : ∀ rest : Fin k → Fin 3 × Fin 4,
            pathWeightR u (Fin.cons ed rest) * (stateV (pathEndState u (Fin.cons ed rest)) : ℝ) =
            edgeWeightR u ed * (pathWeightR (edgeNextState u ed) rest *
              (stateV (pathEndState (edgeNextState u ed) rest) : ℝ)) := by
          intro rest
          simp only [pathWeightR, pathEndState, Fin.cons_zero, Fin.cons_succ, hdead, ↓reduceIte]
          ring
        simp_rw [hfac, ← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (path_sum_V_le k (edgeNextState u ed) hnext_lt)
          (edgeWeightR_nonneg u ed)
    exact le_trans (Finset.sum_le_sum (fun ed _ => hinner ed)) hstep.2.2.2

theorem path_sum_le (L : ℕ) (u : Nat) (hu : u < numStates) :
    ∑ p : Fin L → Fin 3 × Fin 4, pathWeightR u p ≤ (stateV u : ℝ) / (minStateV : ℝ) := by
  have hmin_pos : (0 : ℝ) < (minStateV : ℝ) := by unfold minStateV; norm_num
  rw [le_div_iff₀ hmin_pos, Finset.sum_mul]
  have hle : ∀ p : Fin L → Fin 3 × Fin 4,
      pathWeightR u p * (minStateV : ℝ) ≤ pathWeightR u p * (stateV (pathEndState u p) : ℝ) := by
    intro p
    have hend : ∀ (m : ℕ) (v : Nat) (q : Fin m → Fin 3 × Fin 4),
        v < numStates → pathWeightR v q ≠ 0 → pathEndState v q < numStates := by
      intro m
      induction m with
      | zero => intro v _ hv _; exact hv
      | succ j ih =>
        intro v q hv hnz
        unfold pathWeightR at hnz
        by_cases hdead : (stepState (stateCode v) (q 0).1.val (q 0).2.val).1 = 0
        · simp [hdead] at hnz
        · simp only [hdead, ↓reduceIte] at hnz
          have hnext : edgeNextState v (q 0) < numStates := ((cw_state_spec v hv).2.2.1 (q 0) hdead).1
          exact ih _ _ hnext (right_ne_zero_of_mul hnz)
    by_cases h0 : pathWeightR u p = 0
    · simp [h0]
    · have hlt := hend L u p hu h0
      have hv := (cw_state_spec _ hlt).1
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hv) (pathWeightR_nonneg u p)
  exact le_trans (Finset.sum_le_sum (fun p _ => hle p)) (path_sum_V_le L u hu)


private lemma prod_lag_at_index {n : ℕ} (t : Fin n) :
    ∏ x : Fin n → Fin 4, lagFactor (padGet x t.val) (padGet x (t.val + 1)) (x t) =
      (aR * bR) ^ (4 ^ (n - 1)) := by
  let e : (Fin n → Fin 4) ≃ Fin 4 × ({ i : Fin n // i ≠ t } → Fin 4) :=
    { toFun := fun x => (x t, fun i => x i.1)
      invFun := fun p i => if h : i = t then p.1 else p.2 ⟨i, h⟩
      left_inv := fun x => by funext i; by_cases h : i = t <;> simp [h]
      right_inv := fun p => by
        ext
        · simp
        · rename_i i; simp [i.2] }
  rw [Fintype.prod_equiv e _ (fun p =>
    lagFactor (padGet (e.symm p) t.val) (padGet (e.symm p) (t.val + 1)) p.1) (fun x => by
      have hx : e.symm (e x) = x := e.symm_apply_apply x
      rw [hx]; rfl)]
  rw [Fintype.prod_prod_type_right]
  have hfiber : ∀ g : { i : Fin n // i ≠ t } → Fin 4,
      ∏ c : Fin 4, lagFactor (padGet (e.symm (c, g)) t.val) (padGet (e.symm (c, g)) (t.val + 1)) c =
      aR * bR := by
    intro g
    have hindep1 : ∀ c : Fin 4, padGet (e.symm (c, g)) t.val = padGet (e.symm (0, g)) t.val := by
      intro c; unfold padGet
      split_ifs with h
      · have hne : (⟨t.val - 2, h.2⟩ : Fin n) ≠ t := by intro heq; have := congrArg Fin.val heq; simp at this; omega
        simp only [e, Equiv.coe_fn_symm_mk, hne, ↓reduceDIte]
      · rfl
    have hindep2 : ∀ c : Fin 4, padGet (e.symm (c, g)) (t.val + 1) = padGet (e.symm (0, g)) (t.val + 1) := by
      intro c; unfold padGet
      split_ifs with h
      · have hne : (⟨t.val + 1 - 2, h.2⟩ : Fin n) ≠ t := by intro heq; have := congrArg Fin.val heq; simp at this; omega
        simp only [e, Equiv.coe_fn_symm_mk, hne, ↓reduceDIte]
      · rfl
    simp_rw [hindep1, hindep2]
    generalize padGet (e.symm (0, g)) t.val = p2
    generalize padGet (e.symm (0, g)) (t.val + 1) = p1
    unfold lagFactor
    fin_cases p2 <;> fin_cases p1 <;> (simp only [Fin.prod_univ_four]; simp [mul_comm])
  simp_rw [hfiber, Finset.prod_const, Finset.card_univ]
  congr 1
  have hcard : Fintype.card ({ i : Fin n // i ≠ t } → Fin 4) = 4 ^ (n - 1) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_fin]
    have h1 : Fintype.card { x : Fin n // x = t } = 1 := Fintype.card_unique
    rw [h1]
  exact hcard

theorem prod_wordWeight (n : ℕ) (_hn : 1 ≤ n) :
    ∏ x : Fin n → Fin 4, wordWeight x = (aR * bR) ^ (n * 4 ^ (n - 1)) := by
  simp_rw [listLagWeight_ofFn_eq_prod]
  rw [Finset.prod_comm]
  simp_rw [prod_lag_at_index, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm]

theorem bound_from_covering
    (hcov : ∀ n : ℕ, 1 ≤ n →
      ∑ x : Fin n → Fin 4, ∑ y : Fin n → Fin 4,
        zR ^ (2 * n) * (lamR⁻¹) ^ (lcsLen (List.ofFn x) (List.ofFn y)) * wordWeight x * wordWeight y ≤
      ((2 * n + 1 : ℕ) : ℝ) * ((stateV 0 : ℝ) / (minStateV : ℝ))) :
    c31b ≤ (20 : ℝ) / 29 := by
  set C0 : ℝ := (stateV 0 : ℝ) / (minStateV : ℝ)
  have hC0_pos : 0 < C0 := by
    have hv0 : minStateV ≤ stateV 0 := (cw_state_spec 0 (by decide)).1
    have hm : (0 : ℝ) < (minStateV : ℝ) := by unfold minStateV; norm_num
    exact div_pos (lt_of_lt_of_le hm (by exact_mod_cast hv0)) hm
  set γ : ℝ := ((4 * zR) ^ (4 * boundDen) * (aR * bR) ^ boundDen) / (lamR ^ (2 * boundNum))
  have hγ_gt_one : 1 < γ := by
    have hpow :
        ((zDen ^ (4 * boundDen) * (aDen * bDen) ^ boundDen * lamNum ^ (2 * boundNum) : Nat) : ℝ) <
        (((4 * zNum) ^ (4 * boundDen) * (aNum * bNum) ^ boundDen * lamDen ^ (2 * boundNum) : Nat) : ℝ) := by
      exact_mod_cast power_endgame_ok
    have hden_pos : 0 < lamR ^ (2 * boundNum) := pow_pos lamR_pos _
    dsimp only [γ]
    rw [one_lt_div hden_pos]
    unfold zR aR bR lamR
    have hzd : (0 : ℝ) < (zDen : ℝ) := by unfold zDen; norm_num
    have had : (0 : ℝ) < (aDen : ℝ) := by unfold aDen; norm_num
    have hbd : (0 : ℝ) < (bDen : ℝ) := by unfold bDen; norm_num
    have hld : (0 : ℝ) < (lamDen : ℝ) := by unfold lamDen; norm_num
    have hmul_ab : ((aNum : ℝ) / (aDen : ℝ)) * ((bNum : ℝ) / (bDen : ℝ)) =
        ((aNum : ℝ) * (bNum : ℝ)) / ((aDen : ℝ) * (bDen : ℝ)) := by ring
    have hmul_4z : (4 : ℝ) * ((zNum : ℝ) / (zDen : ℝ)) = (4 * (zNum : ℝ)) / (zDen : ℝ) := by ring
    rw [hmul_4z, hmul_ab, div_pow, div_pow, div_pow, div_mul_div_comm,
        div_lt_div_iff₀ (pow_pos hld _) (mul_pos (pow_pos hzd _) (pow_pos (mul_pos had hbd) _))]
    push_cast at hpow
    linarith
  have hamgm : ∀ n : ℕ, 1 ≤ n →
      ((4 * zR) ^ (4 * n) * (aR * bR) ^ n) * (lamR⁻¹) ^ (2 * expectedLcs4 n) ≤
        (((2 * n + 1 : ℕ) : ℝ) * C0) ^ 2 := by
    intro n hn
    set ι := (Fin n → Fin 4) × (Fin n → Fin 4)
    set N : ℕ := Fintype.card ι
    have hN_eq : N = 4 ^ (2 * n) := by
      dsimp only [N, ι]
      rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← pow_add, two_mul]
    have hN_pos : (0 : ℝ) < (N : ℝ) := by rw [hN_eq]; positivity
    let f : ι → ℝ := fun p =>
      zR ^ (2 * n) * (lamR⁻¹) ^ (lcsLen (List.ofFn p.1) (List.ofFn p.2)) * wordWeight p.1 * wordWeight p.2
    have hf_pos : ∀ p : ι, 0 < f p := fun p => by
      dsimp only [f]
      exact mul_pos (mul_pos (mul_pos (pow_pos zR_pos _) (pow_pos (inv_pos.mpr lamR_pos) _))
        (wordWeight_pos p.1)) (wordWeight_pos p.2)
    have hgm := Real.geom_mean_le_arith_mean_weighted Finset.univ
      (fun _ : ι => (1 : ℝ) / (N : ℝ)) f
      (fun _ _ => by positivity)
      (by simp [Finset.sum_const, Finset.card_univ, N, ne_of_gt hN_pos])
      (fun p _ => le_of_lt (hf_pos p))
    have hrhs : ∑ p : ι, (1 / (N : ℝ)) * f p ≤ (((2 * n + 1 : ℕ) : ℝ) * C0) / (N : ℝ) := by
      rw [← Finset.mul_sum, one_div, inv_mul_eq_div]
      apply div_le_div_of_nonneg_right _ (le_of_lt hN_pos)
      rw [Fintype.sum_prod_type]
      exact hcov n hn
    have hlhs_prod : ∏ p : ι, f p ^ ((1 : ℝ) / (N : ℝ)) = (∏ p : ι, f p) ^ ((1 : ℝ) / (N : ℝ)) := by
      have hgen : ∀ s : Finset ι, ∏ p ∈ s, f p ^ ((1 : ℝ) / (N : ℝ)) = (∏ p ∈ s, f p) ^ ((1 : ℝ) / (N : ℝ)) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha, ih,
            ← Real.mul_rpow (le_of_lt (hf_pos a)) (Finset.prod_nonneg fun p _ => le_of_lt (hf_pos p))]
      exact hgen Finset.univ
    have hprod_f : ∏ p : ι, f p =
        (zR ^ (2 * n)) ^ N *
        (lamR⁻¹) ^ (∑ p : ι, lcsLen (List.ofFn p.1) (List.ofFn p.2)) *
        ((aR * bR) ^ (2 * n * 4 ^ (2 * n - 1))) := by
      dsimp only [f]
      simp_rw [Finset.prod_mul_distrib]
      have h1 : ∏ _p : ι, zR ^ (2 * n) = (zR ^ (2 * n)) ^ N := by
        rw [Finset.prod_const, Finset.card_univ]
      have h2 : ∏ p : ι, (lamR⁻¹) ^ (lcsLen (List.ofFn p.1) (List.ofFn p.2)) =
          (lamR⁻¹) ^ (∑ p : ι, lcsLen (List.ofFn p.1) (List.ofFn p.2)) := by
        rw [Finset.prod_pow_eq_pow_sum]
      have h3 : (∏ p : ι, wordWeight p.1) * (∏ p : ι, wordWeight p.2) =
          (aR * bR) ^ (2 * n * 4 ^ (2 * n - 1)) := by
        rw [Fintype.prod_prod_type, Fintype.prod_prod_type]
        simp_rw [Finset.prod_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
        rw [Finset.prod_pow, prod_wordWeight n hn, ← pow_mul, ← pow_add]
        congr 1
        have hpow_eq : 4 ^ (n - 1) * 4 ^ n = 4 ^ (2 * n - 1) := by
          rw [← pow_add]; congr 1; omega
        calc n * 4 ^ (n - 1) * 4 ^ n + n * 4 ^ (n - 1) * 4 ^ n
            = 2 * n * (4 ^ (n - 1) * 4 ^ n) := by ring
          _ = 2 * n * 4 ^ (2 * n - 1) := by rw [hpow_eq]
      rw [h1, h2, mul_assoc, h3]
    have hgm_eval :
        zR ^ (2 * n) * (lamR⁻¹) ^ (expectedLcs4 n) * (aR * bR) ^ ((n : ℝ) / 2) ≤
        (((2 * n + 1 : ℕ) : ℝ) * C0) / (4 : ℝ) ^ (2 * n) := by
      have hcomb := le_trans (hlhs_prod ▸ hgm) hrhs
      rw [hprod_f] at hcomb
      have hN_cast : (N : ℝ) = (4 : ℝ) ^ (2 * n) := by rw [hN_eq]; push_cast; rfl
      have hnn_z : 0 ≤ (zR ^ (2 * n)) ^ N := pow_nonneg (pow_nonneg (le_of_lt zR_pos) _) _
      have hnn_l : 0 ≤ (lamR⁻¹) ^ (∑ p : ι, lcsLen (List.ofFn p.1) (List.ofFn p.2)) :=
        pow_nonneg (inv_nonneg.mpr (le_of_lt lamR_pos)) _
      have hnn_ab : 0 ≤ (aR * bR) ^ (2 * n * 4 ^ (2 * n - 1)) :=
        pow_nonneg (mul_nonneg (le_of_lt aR_pos) (le_of_lt bR_pos)) _
      rw [Real.mul_rpow (mul_nonneg hnn_z hnn_l) hnn_ab, Real.mul_rpow hnn_z hnn_l] at hcomb
      have ha1 : ((zR ^ (2 * n)) ^ N) ^ ((1 : ℝ) / (N : ℝ)) = zR ^ (2 * n) := by
        rw [← Real.rpow_natCast (zR ^ (2 * n)) N, ← Real.rpow_mul (pow_nonneg (le_of_lt zR_pos) _)]
        simp [ne_of_gt hN_pos]
      have ha2 : ((lamR⁻¹) ^ (∑ p : ι, lcsLen (List.ofFn p.1) (List.ofFn p.2))) ^ ((1 : ℝ) / (N : ℝ)) =
          (lamR⁻¹) ^ (expectedLcs4 n) := by
        rw [← Real.rpow_natCast (lamR⁻¹) _, ← Real.rpow_mul (inv_nonneg.mpr (le_of_lt lamR_pos))]
        congr 1
        unfold expectedLcs4
        rw [Fintype.sum_prod_type]
        have hcard_sq : (Fintype.card (Fin n → Fin 4) : ℝ) * (Fintype.card (Fin n → Fin 4) : ℝ) = (N : ℝ) := by
          dsimp only [N, ι]; rw [Fintype.card_prod, Nat.cast_mul]
        rw [hcard_sq, Nat.cast_sum]
        simp_rw [Nat.cast_sum]
        ring
      have ha3 : ((aR * bR) ^ (2 * n * 4 ^ (2 * n - 1))) ^ ((1 : ℝ) / (N : ℝ)) = (aR * bR) ^ ((n : ℝ) / 2) := by
        rw [← Real.rpow_natCast (aR * bR) _, ← Real.rpow_mul (mul_nonneg (le_of_lt aR_pos) (le_of_lt bR_pos))]
        congr 1
        rw [hN_cast]
        have h4 : (4 : ℝ) ^ (2 * n) = 4 * (4 : ℝ) ^ (2 * n - 1) := by
          have : 2 * n = (2 * n - 1) + 1 := by omega
          conv_lhs => rw [this, pow_succ']
        rw [h4]
        push_cast
        have h4pos : (4 : ℝ) ^ (2 * n - 1) ≠ 0 := by positivity
        field_simp [h4pos]; ring
      rw [ha1, ha2, ha3, hN_cast] at hcomb
      exact hcomb
    have h4n_pos : (0 : ℝ) < (4 : ℝ) ^ (2 * n) := by positivity
    have hmul : (4 : ℝ) ^ (2 * n) * (zR ^ (2 * n) * (lamR⁻¹) ^ (expectedLcs4 n) * (aR * bR) ^ ((n : ℝ) / 2)) ≤
        ((2 * n + 1 : ℕ) : ℝ) * C0 := by
      rwa [le_div_iff₀ h4n_pos, mul_comm] at hgm_eval
    have hsq := mul_self_le_mul_self (by positivity [zR_pos, lamR_pos, aR_pos, bR_pos]) hmul
    have hlhs_sq :
        ((4 : ℝ) ^ (2 * n) * (zR ^ (2 * n) * (lamR⁻¹) ^ (expectedLcs4 n) * (aR * bR) ^ ((n : ℝ) / 2))) *
        ((4 : ℝ) ^ (2 * n) * (zR ^ (2 * n) * (lamR⁻¹) ^ (expectedLcs4 n) * (aR * bR) ^ ((n : ℝ) / 2))) =
        ((4 * zR) ^ (4 * n) * (aR * bR) ^ n) * (lamR⁻¹) ^ (2 * expectedLcs4 n) := by
      have hab_sq : (aR * bR) ^ ((n : ℝ) / 2) * (aR * bR) ^ ((n : ℝ) / 2) = (aR * bR) ^ n := by
        rw [← Real.rpow_add (mul_pos aR_pos bR_pos), add_halves, Real.rpow_natCast]
      have hlam_sq : (lamR⁻¹) ^ (expectedLcs4 n) * (lamR⁻¹) ^ (expectedLcs4 n) =
          (lamR⁻¹) ^ (2 * expectedLcs4 n) := by
        rw [← Real.rpow_add (inv_pos.mpr lamR_pos), two_mul]
      have h4z : (4 : ℝ) ^ (2 * n) * zR ^ (2 * n) * ((4 : ℝ) ^ (2 * n) * zR ^ (2 * n)) = (4 * zR) ^ (4 * n) := by
        rw [← mul_pow, ← pow_add]; congr 1; omega
      calc ((4 : ℝ) ^ (2 * n) * (zR ^ (2 * n) * (lamR⁻¹) ^ (expectedLcs4 n) * (aR * bR) ^ ((n : ℝ) / 2))) *
           ((4 : ℝ) ^ (2 * n) * (zR ^ (2 * n) * (lamR⁻¹) ^ (expectedLcs4 n) * (aR * bR) ^ ((n : ℝ) / 2)))
          = ((4 : ℝ) ^ (2 * n) * zR ^ (2 * n) * ((4 : ℝ) ^ (2 * n) * zR ^ (2 * n))) *
            ((aR * bR) ^ ((n : ℝ) / 2) * (aR * bR) ^ ((n : ℝ) / 2)) *
            ((lamR⁻¹) ^ (expectedLcs4 n) * (lamR⁻¹) ^ (expectedLcs4 n)) := by ring
        _ = ((4 * zR) ^ (4 * n) * (aR * bR) ^ n) * (lamR⁻¹) ^ (2 * expectedLcs4 n) := by
            rw [h4z, hab_sq, hlam_sq]
    rw [hlhs_sq, ← sq] at hsq
    exact hsq
  by_contra hgt
  push Not at hgt
  have hev := (expectedLcs4_tendsto_c31b.eventually (Ioi_mem_nhds hgt))
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N0, hN0⟩ := hev
  have hbound_pow : ∀ n : ℕ, max N0 1 ≤ n → γ ^ n ≤ (((3 * C0) ^ (2 * boundDen)) : ℝ) * (n : ℝ) ^ (2 * boundDen) := by
    intro n hn
    have hn1 : 1 ≤ n := le_trans (le_max_right N0 1) hn
    have hgt_n : (20 : ℝ) / 29 < expectedLcs4 n / (n : ℝ) := hN0 n (le_trans (le_max_left N0 1) hn)
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hexp_ge : ((boundNum : ℝ) / (boundDen : ℝ)) * (n : ℝ) ≤ expectedLcs4 n := by
      unfold boundNum boundDen
      rw [lt_div_iff₀ hn_pos] at hgt_n
      linarith
    have hinv_gt_one : 1 < lamR⁻¹ := (one_lt_inv₀ lamR_pos).mpr lamR_lt_one
    have hlam_mono : (lamR⁻¹) ^ (2 * ((boundNum : ℝ) / (boundDen : ℝ)) * (n : ℝ)) ≤
        (lamR⁻¹) ^ (2 * expectedLcs4 n) :=
      Real.rpow_le_rpow_of_exponent_le (le_of_lt hinv_gt_one) (by linarith)
    have h1 := le_trans (mul_le_mul_of_nonneg_left hlam_mono
      (mul_nonneg (pow_nonneg (by positivity [zR_pos]) _) (pow_nonneg (mul_nonneg (le_of_lt aR_pos) (le_of_lt bR_pos)) _)))
      (hamgm n hn1)
    have h2 := pow_le_pow_left₀ (by positivity [zR_pos, aR_pos, bR_pos, lamR_pos]) h1 boundDen
    have hγn_eq :
        (((4 * zR) ^ (4 * n) * (aR * bR) ^ n) *
          (lamR⁻¹) ^ (2 * ((boundNum : ℝ) / (boundDen : ℝ)) * (n : ℝ))) ^ boundDen = γ ^ n := by
      rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]
      have hlam_pow : ((lamR⁻¹) ^ (2 * ((boundNum : ℝ) / (boundDen : ℝ)) * (n : ℝ))) ^ boundDen =
          (lamR⁻¹) ^ (2 * boundNum * n) := by
        rw [← Real.rpow_natCast _ boundDen, ← Real.rpow_mul (inv_nonneg.mpr (le_of_lt lamR_pos)),
            ← Real.rpow_natCast (lamR⁻¹) (2 * boundNum * n)]
        congr 1
        have hbd : (boundDen : ℝ) ≠ 0 := by unfold boundDen; norm_num
        push_cast; field_simp [hbd]
      rw [hlam_pow]
      dsimp only [γ]
      simp only [mul_pow, ← pow_mul, div_eq_mul_inv, inv_pow]
      rw [show 4 * n * boundDen = 4 * boundDen * n by ring,
          show n * boundDen = boundDen * n by ring]
    rw [hγn_eq] at h2
    have h3 : ((((2 * n + 1 : ℕ) : ℝ) * C0) ^ 2) ^ boundDen ≤
        ((3 * C0) ^ (2 * boundDen)) * (n : ℝ) ^ (2 * boundDen) := by
      rw [← pow_mul, ← mul_pow]
      apply pow_le_pow_left₀ (by positivity)
      have h2n1 : ((2 * n + 1 : ℕ) : ℝ) ≤ 3 * (n : ℝ) := by
        have : 2 * n + 1 ≤ 3 * n := by omega
        exact_mod_cast this
      nlinarith
    exact le_trans h2 h3
  have hlim := tendsto_pow_const_div_const_pow_of_one_lt (2 * boundDen) hγ_gt_one
  have hconst_pos : (0 : ℝ) < 1 / ((3 * C0) ^ (2 * boundDen)) := by positivity
  have hev_small := hlim.eventually (Iio_mem_nhds hconst_pos)
  rw [Filter.eventually_atTop] at hev_small
  obtain ⟨N1, hN1⟩ := hev_small
  set m := max (max N0 1) N1
  have hm1 : max N0 1 ≤ m := le_max_left _ _
  have hm2 : N1 ≤ m := le_max_right _ _
  have hlt := hN1 m hm2
  have hle := hbound_pow m hm1
  have hγm_pos : 0 < γ ^ m := pow_pos (lt_trans zero_lt_one hγ_gt_one) m
  have hC3_pos : 0 < (3 * C0) ^ (2 * boundDen) := by positivity
  rw [div_lt_div_iff₀ hγm_pos hC3_pos] at hlt
  linarith

end Chvatal31b
