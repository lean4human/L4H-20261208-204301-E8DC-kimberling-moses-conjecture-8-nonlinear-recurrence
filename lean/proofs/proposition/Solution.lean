import Mathlib
import Target

def Kimberling8.flag (n : ℕ) : Bool :=
  if n % 3 = 0 then false
  else if n % 3 = 1 then !(Kimberling8.flag (n / 3))
  else !(Kimberling8.flag (2 * (n / 3) + 1))
termination_by n
decreasing_by all_goals omega

theorem Kimberling8.flag_zero (n : ℕ) : Kimberling8.flag (3 * n) = false := by
  rw [Kimberling8.flag]
  simp

theorem Kimberling8.flag_one (n : ℕ) :
    Kimberling8.flag (3 * n + 1) = !(Kimberling8.flag n) := by
  rw [Kimberling8.flag]
  simp only [show (3 * n + 1) % 3 = 1 by omega, show (3 * n + 1) / 3 = n by omega,
    one_ne_zero, ite_false, ite_true]

theorem Kimberling8.flag_two (n : ℕ) :
    Kimberling8.flag (3 * n + 2) = !(Kimberling8.flag (2 * n + 1)) := by
  rw [Kimberling8.flag]
  norm_num [show (3 * n + 2) % 3 = 2 by omega, show (3 * n + 2) / 3 = n by omega]

private def Kimberling8.a (n : ℕ) : ℕ :=
  7 * n + (if Kimberling8.flag n then 4 else 3)

private def Kimberling8.position (n r : ℕ) : ℕ :=
  if r < 2 then r + 1
  else if r = 2 then (if Kimberling8.flag n then 3 else 4)
  else r + 2

private def Kimberling8.b (k : ℕ) : ℕ :=
  7 * (k / 6) + Kimberling8.position (k / 6) (k % 6)

private theorem Kimberling8.b_at (n r : ℕ) (hr : r < 6) :
    Kimberling8.b (6 * n + r) = 7 * n + Kimberling8.position n r := by
  unfold Kimberling8.b
  rw [show (6 * n + r) / 6 = n by omega, show (6 * n + r) % 6 = r by omega]

private theorem Kimberling8.position_bounds (n r : ℕ) (hr : r < 6) :
    1 ≤ Kimberling8.position n r ∧ Kimberling8.position n r ≤ 7 := by
  unfold Kimberling8.position
  split_ifs <;> omega

private theorem Kimberling8.position_strict (n r s : ℕ) (h : r < s) :
    Kimberling8.position n r < Kimberling8.position n s := by
  unfold Kimberling8.position
  split_ifs <;> omega

private theorem Kimberling8.canonical :
    KimberlingMosesConjecture8.OffsetOneSolution Kimberling8.a Kimberling8.b := by
  constructor
  · intro i j hij
    unfold Kimberling8.a
    split_ifs <;> omega
  · intro i j hij
    have hi := Kimberling8.position_bounds (i / 6) (i % 6) (Nat.mod_lt _ (by decide))
    have hj := Kimberling8.position_bounds (j / 6) (j % 6) (Nat.mod_lt _ (by decide))
    unfold Kimberling8.b
    by_cases h : i / 6 = j / 6
    · rw [h]
      exact Nat.add_lt_add_left (Kimberling8.position_strict _ _ _ (by omega)) _
    · omega
  · intro n
    unfold Kimberling8.a
    split_ifs <;> omega
  · intro k
    have hp := Kimberling8.position_bounds (k / 6) (k % 6) (Nat.mod_lt _ (by decide))
    unfold Kimberling8.b
    omega
  · intro i k
    have hp := Kimberling8.position_bounds (k / 6) (k % 6) (Nat.mod_lt _ (by decide))
    unfold Kimberling8.a Kimberling8.b
    by_cases h : k / 6 = i
    · rw [h]
      unfold Kimberling8.position
      split_ifs <;> omega
    · split_ifs <;> omega
  · intro x hx
    let n := (x - 1) / 7
    let r := (x - 1) % 7
    have hr : r < 7 := Nat.mod_lt _ (by decide)
    have hxr : x = 7 * n + r + 1 := by dsimp [n, r]; omega
    rw [hxr]
    interval_cases r
    · exact Or.inr ⟨6 * n + 0, by
        rw [Kimberling8.b_at _ _ (by decide)]
        norm_num [Kimberling8.position]⟩
    · exact Or.inr ⟨6 * n + 1, by
        rw [Kimberling8.b_at _ _ (by decide)]
        norm_num [Kimberling8.position]⟩
    · cases h : Kimberling8.flag n
      · exact Or.inl ⟨n, by simp [Kimberling8.a, h, Nat.add_assoc]⟩
      · exact Or.inr ⟨6 * n + 2, by
          rw [Kimberling8.b_at _ _ (by decide)]
          norm_num [Kimberling8.position, h, Nat.add_assoc]⟩
    · cases h : Kimberling8.flag n
      · exact Or.inr ⟨6 * n + 2, by
          rw [Kimberling8.b_at _ _ (by decide)]
          norm_num [Kimberling8.position, h, Nat.add_assoc]⟩
      · exact Or.inl ⟨n, by simp [Kimberling8.a, h, Nat.add_assoc]⟩
    · exact Or.inr ⟨6 * n + 3, by
        rw [Kimberling8.b_at _ _ (by decide)]
        norm_num [Kimberling8.position, Nat.add_assoc]⟩
    · exact Or.inr ⟨6 * n + 4, by
        rw [Kimberling8.b_at _ _ (by decide)]
        norm_num [Kimberling8.position, Nat.add_assoc]⟩
    · exact Or.inr ⟨6 * n + 5, by
        rw [Kimberling8.b_at _ _ (by decide)]
        norm_num [Kimberling8.position, Nat.add_assoc]⟩
  · norm_num [Kimberling8.b, Kimberling8.position]
  · intro n
    let k := n / 3
    have hn : n = 3 * k + n % 3 := by dsimp [k]; omega
    have hr : n % 3 < 3 := Nat.mod_lt _ (by decide)
    rw [hn]
    generalize n % 3 = r at hr ⊢
    interval_cases r
    · rw [show 2 * (3 * k + 0) = 6 * k + 0 by omega,
        show 4 * (3 * k + 0) = 6 * (2 * k) + 0 by omega,
        Kimberling8.b_at _ _ (by decide), Kimberling8.b_at _ _ (by decide)]
      simp [Kimberling8.a, Kimberling8.flag_zero, Kimberling8.position]
      omega
    · rw [show 2 * (3 * k + 1) = 6 * k + 2 by omega,
        show 4 * (3 * k + 1) = 6 * (2 * k) + 4 by omega,
        Kimberling8.b_at _ _ (by decide), Kimberling8.b_at _ _ (by decide)]
      simp [Kimberling8.a, Kimberling8.flag_one, Kimberling8.position]
      cases Kimberling8.flag k <;> simp <;> omega
    · rw [show 2 * (3 * k + 2) = 6 * k + 4 by omega,
        show 4 * (3 * k + 2) = 6 * (2 * k + 1) + 2 by omega,
        Kimberling8.b_at _ _ (by decide), Kimberling8.b_at _ _ (by decide)]
      simp [Kimberling8.a, Kimberling8.flag_two, Kimberling8.position]
      cases Kimberling8.flag (2 * k + 1) <;> simp <;> omega

private theorem Kimberling8.prefix_agree (b d : ℕ → ℕ) (hb : StrictMono b) (hd : StrictMono d)
    (k : ℕ) (same : ∀ x ≤ b k, x ∈ Set.range b ↔ x ∈ Set.range d) :
    ∀ j ≤ k, b j = d j := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j earlier =>
    intro hj
    have hjle : b j ≤ b k := hb.monotone hj
    obtain ⟨l, hl⟩ := (same (b j) hjle).mp ⟨j, rfl⟩
    rcases lt_trichotomy l j with hlt | heq | hgt
    · have ha := earlier l hlt (Nat.le_trans hlt.le hj)
      have hbl := hb hlt
      omega
    · exact heq ▸ hl.symm
    · have hdlt : d j < b j := (hd hgt).trans_eq hl
      obtain ⟨s, hs⟩ := (same (d j) (hdlt.le.trans hjle)).mpr ⟨j, rfl⟩
      have hslt : s < j := hb.lt_iff_lt.mp (hs ▸ hdlt)
      have ha := earlier s hslt (Nat.le_trans hslt.le hj)
      have hd' := hd hslt
      omega

private theorem Kimberling8.complement_iff {a b : ℕ → ℕ}
    (hs : KimberlingMosesConjecture8.OffsetOneSolution a b) {x : ℕ} (hx : 0 < x) :
    x ∈ Set.range b ↔ x ∉ Set.range a := by
  constructor
  · rintro ⟨j, rfl⟩ ⟨i, hi⟩
    exact hs.disjoint i j hi
  · intro h
    exact (hs.covers x hx).resolve_left h

private theorem Kimberling8.next_equal {a b c d : ℕ → ℕ}
    (hab : KimberlingMosesConjecture8.OffsetOneSolution a b)
    (hcd : KimberlingMosesConjecture8.OffsetOneSolution c d) (n : ℕ)
    (hearlier : ∀ i < n, a i = c i) (hle : a n ≤ c n) : a n = c n := by
  have hba : b (4 * n) < a n := by
    rw [hab.equation n]
    omega
  have hsame (x : ℕ) (hx : x ≤ b (4 * n)) : x ∈ Set.range b ↔ x ∈ Set.range d := by
    by_cases hp : 0 < x
    · rw [Kimberling8.complement_iff hab hp, Kimberling8.complement_iff hcd hp]
      apply not_congr
      constructor
      · rintro ⟨i, hi⟩
        have hit : i < n := hab.a_mono.lt_iff_lt.mp (by omega)
        exact ⟨i, (hearlier i hit).symm.trans hi⟩
      · rintro ⟨i, hi⟩
        have hit : i < n := hcd.a_mono.lt_iff_lt.mp (by omega)
        exact ⟨i, (hearlier i hit).trans hi⟩
    · have hnotb : x ∉ Set.range b := fun ⟨i, hi⟩ => hp (hi ▸ hab.b_pos i)
      have hnotd : x ∉ Set.range d := fun ⟨i, hi⟩ => hp (hi ▸ hcd.b_pos i)
      simp [hnotb, hnotd]
  have hprefix := Kimberling8.prefix_agree b d hab.b_mono hcd.b_mono (4 * n) hsame
  rw [hab.equation n, hcd.equation n, hprefix (4 * n) le_rfl, hprefix (2 * n) (by omega)]

theorem Kimberling8.upper_iff_flag {a b : ℕ → ℕ}
    (hs : KimberlingMosesConjecture8.OffsetOneSolution a b) (n : ℕ) :
    a n = 7 * n + 4 ↔ Kimberling8.flag n = true := by
  have heq (n : ℕ) : a n = Kimberling8.a n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      rcases le_total (a n) (Kimberling8.a n) with h | h
      · exact Kimberling8.next_equal hs Kimberling8.canonical n ih h
      · exact (Kimberling8.next_equal Kimberling8.canonical hs n
          (fun i hi => (ih i hi).symm) h).symm
  rw [heq]
  cases h : Kimberling8.flag n <;> simp [Kimberling8.a, h]

private theorem Kimberling8.flag_true_every_nine (n : ℕ) :
    Kimberling8.flag (9 * n + 1) = true := by
  rw [show 9 * n + 1 = 3 * (3 * n) + 1 by omega,
    Kimberling8.flag_one, Kimberling8.flag_zero]
  rfl

private def Kimberling8.is_period (p : ℕ) : Prop :=
  0 < p ∧ ∃ u, ∀ n, u ≤ n → Kimberling8.flag (n + p) = Kimberling8.flag n

private theorem Kimberling8.flag_aperiodic : ¬ ∃ p, Kimberling8.is_period p := by
  classical
  intro hex
  let p := Nat.find hex
  obtain ⟨hp, start, hper⟩ := Nat.find_spec hex
  change 0 < p at hp
  change ∀ n, start ≤ n → Kimberling8.flag (n + p) = Kimberling8.flag n at hper
  have hnotdiv : ¬ 3 ∣ p := by
    rintro ⟨q, hq⟩
    have hqpos : 0 < q := by omega
    have hqperiod : Kimberling8.is_period q := by
      refine ⟨hqpos, start, fun n hn => ?_⟩
      have h := hper (3 * n + 1) (by omega)
      rw [show 3 * n + 1 + p = 3 * (n + q) + 1 by omega,
        Kimberling8.flag_one, Kimberling8.flag_one] at h
      exact Bool.not_injective h
    have hmin := Nat.find_min' hex hqperiod
    change p ≤ q at hmin
    omega
  have hzero (n : ℕ) (hmod : n % 3 = 0) : Kimberling8.flag n = false := by
    rw [show n = 3 * (n / 3) by omega, Kimberling8.flag_zero]
  let n := 9 * start + 1
  have hn : start ≤ n := by dsimp [n]; omega
  have htrue : Kimberling8.flag n = true := Kimberling8.flag_true_every_nine start
  have h1 := hper n hn
  have h2 := hper (n + p) (by omega)
  have hnotmod : p % 3 ≠ 0 := fun h => hnotdiv (Nat.dvd_of_mod_eq_zero h)
  have hm : p % 3 = 1 ∨ p % 3 = 2 := by omega
  have hr : (n + p) % 3 = 0 ∨ (n + p + p) % 3 = 0 := by
    rcases hm with hm | hm
    · right
      rw [show n + p + p = 3 * (3 * start + 2 * (p / 3) + 1) by dsimp [n]; omega]
      simp
    · left
      rw [show n + p = 3 * (3 * start + p / 3 + 1) by dsimp [n]; omega]
      simp
  rcases hr with h | h
  · rw [htrue, hzero _ h] at h1
    contradiction
  · rw [hzero _ h, h1, htrue] at h2
    contradiction

private theorem Kimberling8.gap_period {r : ℕ → ℕ} (hr : StrictMono r)
    (bound : ℕ) (hbound : ∀ n, r (n + 1) - r n ≤ bound)
    (E : LinearRecurrence ℚ) (hE : E.IsSolution (fun n => (r n : ℚ))) :
    ∃ p > 0, ∃ N, ∀ n, N ≤ n →
      r (n + p + 1) - r (n + p) = r (n + 1) - r n := by
  let gap (n : ℕ) := r (n + 1) - r n
  let g (n : ℕ) := (gap n : ℚ)
  have hg (n : ℕ) : g n = (r (n + 1) : ℚ) - (r n : ℚ) :=
    Nat.cast_sub (hr.monotone (by omega))
  have hstep (j : ℕ) : (r (j + E.order) : ℚ) = ∑ i, E.coeffs i * (r (j + i.val) : ℚ) := hE j
  have hgsol : E.IsSolution g := by
    intro n
    simp only [hg]
    rw [show n + E.order + 1 = n + 1 + E.order by omega, hstep (n + 1), hstep n,
      ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_sub, show n + 1 + j.val = n + j.val + 1 by omega]
  let memory (n : ℕ) (j : Fin E.order) : Fin (bound + 1) :=
    ⟨gap (n + j.val), Nat.lt_succ_of_le (hbound _)⟩
  obtain ⟨x, y, hxy, hmem⟩ := Finite.exists_ne_map_eq_of_infinite memory
  have key (a b : ℕ) (hab : a < b) (hm : memory a = memory b) :
      ∃ p > 0, ∃ N, ∀ n, N ≤ n → gap (n + p) = gap n := by
    have hshift (k : ℕ) : E.IsSolution (fun n => g (k + n)) := by
      intro n
      simpa only [Nat.add_assoc] using hgsol (k + n)
    have tailEq : (fun n => g (a + n)) = (fun n => g (b + n)) := by
      have initEq (j : Fin E.order) : g (a + j.val) = g (b + j.val) := by
        have h := congrArg Fin.val (congrFun hm j)
        change gap (a + j.val) = gap (b + j.val) at h
        exact congrArg (fun k : ℕ => (k : ℚ)) h
      exact (E.eq_mk_of_is_sol_of_eq_init' (hshift a) initEq).trans
        (E.eq_mk_of_is_sol_of_eq_init' (hshift b) (fun _ => rfl)).symm
    refine ⟨b - a, by omega, a, fun n hn => ?_⟩
    have eqn := congrFun tailEq (n - a)
    rw [show a + (n - a) = n by omega,
      show b + (n - a) = n + (b - a) by omega] at eqn
    change (gap n : ℚ) = (gap (n + (b - a)) : ℚ) at eqn
    exact_mod_cast eqn.symm
  rcases lt_or_gt_of_ne hxy with hlt | hgt
  · exact key x y hlt hmem
  · exact key y x hgt hmem.symm

private theorem Kimberling8.range_period {r : ℕ → ℕ} (hr : StrictMono r) {p N : ℕ}
    (hp : 0 < p) (hper : ∀ n, N ≤ n →
      r (n + p + 1) - r (n + p) = r (n + 1) - r n) :
    ∃ L > 0, ∃ S, ∀ n, S ≤ n → (n + L ∈ Set.range r ↔ n ∈ Set.range r) := by
  let L := r (N + p) - r N
  have hL : 0 < L := by
    dsimp [L]
    exact Nat.sub_pos_of_lt (hr (by omega))
  have hshift (n : ℕ) (hn : N ≤ n) : r (n + p) = r n + L := by
    induction n, hn using Nat.le_induction with
    | base =>
      dsimp [L]
      have h := hr.monotone (show N ≤ N + p by omega)
      omega
    | succ n hn ih =>
      have h := hper n hn
      have h₁ := hr.monotone (show n ≤ n + 1 by omega)
      have h₂ := hr.monotone (show n + p ≤ n + p + 1 by omega)
      rw [show n + 1 + p = n + p + 1 by omega]
      omega
  refine ⟨L, hL, r N, fun n hn => ?_⟩
  constructor
  · rintro ⟨j, hj⟩
    have hjle : N + p ≤ j := hr.le_iff_le.mp (by rw [hshift N le_rfl, hj]; omega)
    have h := hshift (j - p) (by omega)
    rw [show j - p + p = j by omega, hj] at h
    exact ⟨j - p, by omega⟩
  · rintro ⟨j, rfl⟩
    exact ⟨j + p, hshift j (hr.le_iff_le.mp hn)⟩

theorem wishpool_solution : wishpool_target_prop := by
  intro a b r hab henum
  rcases henum with ⟨hr, hrange⟩
  have hmatch (n : ℕ) : n ∈ Set.range r ↔ Kimberling8.flag n = true := by
    rw [hrange]
    exact Kimberling8.upper_iff_flag hab n
  have hbound (j : ℕ) : r (j + 1) - r j ≤ 9 := by
    let n := (r j + 8) / 9
    have h₁ : r j < 9 * n + 1 := by dsimp [n]; omega
    have h₂ : 9 * n + 1 ≤ r j + 9 := by dsimp [n]; omega
    obtain ⟨i, hi⟩ := (hmatch (9 * n + 1)).mpr (Kimberling8.flag_true_every_nine n)
    have hji : j < i := hr.lt_iff_lt.mp (hi ▸ h₁)
    have h := hr.monotone (show j + 1 ≤ i by omega)
    omega
  rintro ⟨E, _horder, hE⟩
  obtain ⟨p, hp, N, hper⟩ := Kimberling8.gap_period hr 9 hbound E hE
  obtain ⟨L, hL, S, hperiod⟩ := Kimberling8.range_period hr hp hper
  apply Kimberling8.flag_aperiodic
  refine ⟨L, hL, S, fun n hn => ?_⟩
  have hf : Kimberling8.flag (n + L) = true ↔ Kimberling8.flag n = true :=
    (hmatch (n + L)).symm.trans ((hperiod n hn).trans (hmatch n))
  cases h₁ : Kimberling8.flag (n + L) <;> cases h₂ : Kimberling8.flag n <;> simp_all
