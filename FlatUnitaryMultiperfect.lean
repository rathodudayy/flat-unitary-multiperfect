/-
  Complete Abundancy Bound for Flat Unitary Multiperfect Numbers
  ==============================================================
  Theorem: Every flat unitary multiperfect number n = 2^a * m (a >= 0,
  m >= 1 odd and squarefree, sigma*(n) = k * n for an integer k >= 1)
  satisfies k <= 2. Moreover, the only such number with k = 1 is n = 1,
  and the bound k <= 2 is sharp, witnessed by the three flat unitary
  perfect numbers classified by S. W. Graham (1989):
      6 = 2 * 3,  60 = 2^2 * 3 * 5,  87360 = 2^6 * 3 * 5 * 7 * 13.

  Combined with S. W. Graham (1989, Fibonacci Quart. 27(4), 317-322),
  this yields the complete classification of ALL flat unitary multiperfect
  numbers for ALL k >= 1: {1, 6, 60, 87360}.

  This file is 100% standalone Lean 4.36.0 (zero external dependencies,
  zero sorry, zero admit, zero native_decide, only Lean's standard core
  axioms: [propext, Classical.choice, Quot.sound]).
-/

namespace FlatUnitaryMultiperfect

/-! ## Core Definitions -/

/-- Textbook primality on natural numbers. -/
def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

/-- List of all positive unitary divisors of `n` (`gcd(d, n/d) = 1`). -/
def unitaryDivisors (n : Nat) : List Nat :=
  (List.range (n + 1)).filter (fun d => decide (0 < d ∧ d ∣ n ∧ Nat.gcd d (n / d) = 1))

/-- Sum of positive unitary divisors `sigma*(n)`. -/
def sigmaStar (n : Nat) : Nat :=
  (unitaryDivisors n).sum

/-- `m` is squarefree iff no square `d^2` with `d > 1` divides `m`. -/
def IsSquarefree (m : Nat) : Prop :=
  ∀ d : Nat, d * d ∣ m → d = 1

/-- `n` is a flat unitary `k`-perfect number: `n = 2^a * m` with `m >= 1` odd
    and squarefree, and `sigma*(n) = k * n`. -/
def IsFlatUnitaryMultiperfect (n k : Nat) : Prop :=
  ∃ a m : Nat, 1 ≤ m ∧ m % 2 = 1 ∧ IsSquarefree m ∧ n = 2 ^ a * m ∧ sigmaStar n = k * n

/-! ## Section 1: Elementary List, Divisibility, Primes, and Unique Factorization -/

theorem perm_sum_eq {l₁ l₂ : List Nat} (h : List.Perm l₁ l₂) : l₁.sum = l₂.sum := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [List.sum_cons, ih]
  | swap x y l => simp [List.sum_cons]; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem perm_prod_eq {l₁ l₂ : List Nat} (h : List.Perm l₁ l₂) : l₁.prod = l₂.prod := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [List.prod_cons, ih]
  | swap x y l => simp [List.prod_cons, Nat.mul_left_comm]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem list_prod_pos {L : List Nat} (h : ∀ x ∈ L, 0 < x) : 0 < L.prod := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.prod_cons]
    exact Nat.mul_pos (h a (by simp)) (ih (fun x hx => h x (by simp [hx])))

theorem list_prod_dvd_of_mem {a : Nat} {L : List Nat} (h : a ∈ L) : a ∣ L.prod := by
  induction L with
  | nil => cases h
  | cons b t ih =>
    simp only [List.prod_cons]
    cases List.mem_cons.mp h with
    | inl heq => subst heq; exact Nat.dvd_mul_right a t.prod
    | inr hmem => exact Nat.dvd_trans (ih hmem) (Nat.dvd_mul_left t.prod b)

theorem list_map_sum_mul (c : Nat) (L : List Nat) :
    (L.map (fun x => c * x)).sum = c * L.sum := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, ih, Nat.mul_add]

theorem perm_of_nodup_iff {α : Type} [DecidableEq α] {l₁ l₂ : List α}
    (h₁ : l₁.Nodup) (h₂ : l₂.Nodup) (hiff : ∀ x, x ∈ l₁ ↔ x ∈ l₂) :
    List.Perm l₁ l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => exact List.Perm.nil
    | cons b t =>
      have : b ∈ ([] : List α) := (hiff b).mpr (by simp)
      cases this
  | cons a t ih =>
    have ha_not_t : a ∉ t := (List.nodup_cons.mp h₁).1
    have ht_nd : t.Nodup := (List.nodup_cons.mp h₁).2
    have ha_in_l₂ : a ∈ l₂ := (hiff a).mp (by simp)
    have hperm₂ : List.Perm l₂ (a :: l₂.erase a) := List.perm_cons_erase ha_in_l₂
    have hnd_e : (a :: l₂.erase a).Nodup := (List.Perm.nodup_iff hperm₂).mp h₂
    have ha_not_e : a ∉ l₂.erase a := (List.nodup_cons.mp hnd_e).1
    have he_nd : (l₂.erase a).Nodup := (List.nodup_cons.mp hnd_e).2
    have hsub : ∀ x, x ∈ t ↔ x ∈ l₂.erase a := by
      intro x
      constructor
      · intro hx
        have hne : x ≠ a := fun h => ha_not_t (h ▸ hx)
        have hmem2 : x ∈ l₂ := (hiff x).mp (by simp [hx])
        have hmem3 : x ∈ a :: l₂.erase a := hperm₂.subset hmem2
        cases List.mem_cons.mp hmem3 with
        | inl h => exact absurd h hne
        | inr h => exact h
      · intro hx
        have hne : x ≠ a := fun h => ha_not_e (h ▸ hx)
        have hmem2 : x ∈ l₂ := hperm₂.symm.subset (by simp [hx])
        have hmem1 : x ∈ a :: t := (hiff x).mpr hmem2
        cases List.mem_cons.mp hmem1 with
        | inl h => exact absurd h hne
        | inr h => exact h
    exact (List.Perm.cons a (ih ht_nd he_nd hsub)).trans hperm₂.symm

theorem nodup_singleton {α : Type} (a : α) : [a].Nodup :=
  List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩

theorem nodup_filter {α : Type} (p : α → Bool) {L : List α} (h : L.Nodup) : (L.filter p).Nodup := by
  induction L with
  | nil => exact List.nodup_nil
  | cons a t ih =>
    have ha : a ∉ t := (List.nodup_cons.mp h).1
    have ht : t.Nodup := (List.nodup_cons.mp h).2
    simp only [List.filter_cons]
    cases p a
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact ih ht
    · simp only [↓reduceIte, List.nodup_cons]
      exact ⟨fun hmem => ha (List.mem_filter.mp hmem).1, ih ht⟩

theorem nodup_map_on {α β : Type} {f : α → β} {L : List α}
    (hinj : ∀ x ∈ L, ∀ y ∈ L, f x = f y → x = y) (h : L.Nodup) : (L.map f).Nodup := by
  induction L with
  | nil => exact List.nodup_nil
  | cons a t ih =>
    have ha : a ∉ t := (List.nodup_cons.mp h).1
    have ht : t.Nodup := (List.nodup_cons.mp h).2
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih (fun x hx y hy => hinj x (by simp [hx]) y (by simp [hy])) ht⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨y, hy, hfy⟩
    have heq : y = a := hinj y (by simp [hy]) a (by simp) hfy
    exact ha (heq ▸ hy)

theorem nodup_erase {α : Type} [BEq α] [LawfulBEq α] (a : α) {L : List α} (h : L.Nodup) :
    (L.erase a).Nodup := by
  induction L with
  | nil => exact List.nodup_nil
  | cons b t ih =>
    have hb : b ∉ t := (List.nodup_cons.mp h).1
    have ht : t.Nodup := (List.nodup_cons.mp h).2
    simp only [List.erase_cons]
    cases hba : (b == a)
    · simp only [Bool.false_eq_true, ↓reduceIte, List.nodup_cons]
      exact ⟨fun hmem => hb (List.mem_of_mem_erase hmem), ih ht⟩
    · simp only [↓reduceIte]; exact ht

theorem list_prod_map_le {L : List Nat} {f g : Nat → Nat} (h : ∀ x ∈ L, f x ≤ g x) :
    (L.map f).prod ≤ (L.map g).prod := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.prod_cons]
    exact Nat.mul_le_mul (h a (by simp)) (ih (fun x hx => h x (by simp [hx])))

theorem list_sum_ge_one_of_mem {L : List Nat} (h : 1 ∈ L) : 1 ≤ L.sum := by
  induction L with
  | nil => cases h
  | cons a t ih =>
    simp only [List.sum_cons]
    cases List.mem_cons.mp h with
    | inl heq => omega
    | inr hmem => have := ih hmem; omega

theorem le_foldr_max_init (init : Nat) (L : List Nat) : init ≤ L.foldr max init := by
  induction L with
  | nil => exact Nat.le_refl init
  | cons a t ih =>
    simp only [List.foldr_cons]
    exact Nat.le_trans ih (Nat.le_max_right _ _)

theorem mem_le_foldr_max (init : Nat) {L : List Nat} {x : Nat} (hx : x ∈ L) :
    x ≤ L.foldr max init := by
  induction L with
  | nil => cases hx
  | cons a t ih =>
    simp only [List.foldr_cons]
    cases List.mem_cons.mp hx with
    | inl h => subst h; exact Nat.le_max_left _ _
    | inr h => exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

theorem IsPrime.two_le {p : Nat} (hp : IsPrime p) : 2 ≤ p := hp.1
theorem IsPrime.pos {p : Nat} (hp : IsPrime p) : 0 < p := by have := hp.1; omega
theorem IsPrime.ne_one {p : Nat} (hp : IsPrime p) : p ≠ 1 := by have := hp.1; omega
theorem IsPrime.ne_zero {p : Nat} (hp : IsPrime p) : p ≠ 0 := by have := hp.1; omega

theorem IsPrime.dvd_mul {p a b : Nat} (hp : IsPrime p) (h : p ∣ a * b) : p ∣ a ∨ p ∣ b := by
  by_cases ha : p ∣ a
  · exact Or.inl ha
  · right
    have hg_dvd_p : Nat.gcd p a ∣ p := Nat.gcd_dvd_left p a
    have hg_eq : Nat.gcd p a = 1 := by
      rcases hp.2 _ hg_dvd_p with h1 | hp'
      · exact h1
      · exfalso
        apply ha
        rw [← hp']
        exact Nat.gcd_dvd_right p a
    have h1 : p ∣ p * b := Nat.dvd_mul_right p b
    have hgcd : p ∣ Nat.gcd (p * b) (a * b) := Nat.dvd_gcd h1 h
    rw [Nat.gcd_mul_right, hg_eq, Nat.one_mul] at hgcd
    exact hgcd

theorem IsPrime.dvd_prod {p : Nat} {L : List Nat} (hp : IsPrime p) (h : p ∣ L.prod) :
    ∃ x ∈ L, p ∣ x := by
  induction L with
  | nil =>
    simp only [List.prod_nil] at h
    exact absurd (Nat.eq_one_of_dvd_one h) hp.ne_one
  | cons a t ih =>
    simp only [List.prod_cons] at h
    rcases hp.dvd_mul h with ha | ht
    · exact ⟨a, by simp, ha⟩
    · rcases ih ht with ⟨x, hx, hpx⟩
      exact ⟨x, by simp [hx], hpx⟩

theorem IsPrime.dvd_pow {p a n : Nat} (hp : IsPrime p) (h : p ∣ a ^ n) : p ∣ a := by
  induction n with
  | zero =>
    simp only [Nat.pow_zero] at h
    exact absurd (Nat.eq_one_of_dvd_one h) hp.ne_one
  | succ k ih =>
    rw [Nat.pow_succ] at h
    rcases hp.dvd_mul h with hk | ha
    · exact ih hk
    · exact ha

theorem IsPrime.dvd_prime {p q : Nat} (hp : IsPrime p) (hq : IsPrime q) (h : p ∣ q) : p = q := by
  rcases hq.2 p h with h1 | h2
  · exact absurd h1 hp.ne_one
  · exact h2

theorem dvd_mul_cancel_prime {p a b : Nat} (hp : IsPrime p) (hnd : ¬ p ∣ a) (h : a ∣ p * b) :
    a ∣ b := by
  rcases h with ⟨q, hq⟩
  have hp_dvd : p ∣ a * q := ⟨b, by rw [← hq, Nat.mul_comm]⟩
  rcases hp.dvd_mul hp_dvd with ha | hq'
  · exact absurd ha hnd
  · rcases hq' with ⟨q', rfl⟩
    refine ⟨q', ?_⟩
    have hmul : p * b = p * (a * q') := by
      calc p * b = a * (p * q') := hq
        _ = p * (a * q') := by rw [Nat.mul_left_comm]
    exact Nat.eq_of_mul_eq_mul_left hp.pos hmul

theorem prime_sq_dvd_prod_cases {q : Nat} {L : List Nat} (hq : IsPrime q) (hnd : L.Nodup)
    (h : q * q ∣ (L.map (· + 1)).prod) :
    (∃ p ∈ L, q * q ∣ p + 1) ∨
    (∃ p₁ ∈ L, ∃ p₂ ∈ L, p₁ ≠ p₂ ∧ q ∣ p₁ + 1 ∧ q ∣ p₂ + 1) := by
  induction L with
  | nil =>
    simp only [List.map_nil, List.prod_nil] at h
    have hq1 : q ∣ 1 := Nat.dvd_trans (Nat.dvd_mul_right q q) h
    exact absurd (Nat.eq_one_of_dvd_one hq1) hq.ne_one
  | cons a t ih =>
    simp only [List.map_cons, List.prod_cons] at h
    have ha_not_t : a ∉ t := (List.nodup_cons.mp hnd).1
    have ht_nd : t.Nodup := (List.nodup_cons.mp hnd).2
    by_cases ha1 : q ∣ a + 1
    · by_cases ha2 : q * q ∣ a + 1
      · exact Or.inl ⟨a, by simp, ha2⟩
      · rcases ha1 with ⟨c, hc⟩
        have hq_dvd_rest : q ∣ (t.map (· + 1)).prod := by
          have hq_mul : q * q ∣ q * (c * (t.map (· + 1)).prod) := by
            simpa [hc, Nat.mul_assoc] using h
          have hq_dvd_cprod : q ∣ c * (t.map (· + 1)).prod :=
            (Nat.mul_dvd_mul_iff_left hq.pos).mp hq_mul
          rcases hq.dvd_mul hq_dvd_cprod with hqc | hqt
          · exfalso
            apply ha2
            rcases hqc with ⟨c', rfl⟩
            exact ⟨c', by rw [hc, Nat.mul_assoc]⟩
          · exact hqt
        rcases hq.dvd_prod hq_dvd_rest with ⟨x, hx, hqx⟩
        rcases List.mem_map.mp hx with ⟨b, hb, rfl⟩
        have hab : a ≠ b := fun heq => ha_not_t (heq ▸ hb)
        exact Or.inr ⟨a, by simp, b, by simp [hb], hab, ⟨c, hc⟩, hqx⟩
    · have hnd_a : ¬ q ∣ a + 1 := ha1
      have h1 : q ∣ (t.map (· + 1)).prod := by
        have : q ∣ (a + 1) * (t.map (· + 1)).prod :=
          Nat.dvd_trans (Nat.dvd_mul_right q q) h
        rcases hq.dvd_mul this with ha' | ht'
        · exact absurd ha' hnd_a
        · exact ht'
      rcases h1 with ⟨r, hr⟩
      have h2 : q * q ∣ (a + 1) * (q * r) := by rwa [← hr]
      have h3 : q ∣ (a + 1) * r := by
        have : q * q ∣ q * ((a + 1) * r) := by
          simpa [Nat.mul_left_comm] using h2
        exact (Nat.mul_dvd_mul_iff_left hq.pos).mp this
      rcases hq.dvd_mul h3 with ha' | hr'
      · exact absurd ha' hnd_a
      · have hsq_t : q * q ∣ (t.map (· + 1)).prod := by
          rcases hr' with ⟨r', rfl⟩
          exact ⟨r', by rw [hr, Nat.mul_assoc]⟩
        rcases ih ht_nd hsq_t with ⟨p, hp, hpp⟩ | ⟨p₁, hp₁, p₂, hp₂, hne, hq₁, hq₂⟩
        · exact Or.inl ⟨p, by simp [hp], hpp⟩
        · exact Or.inr ⟨p₁, by simp [hp₁], p₂, by simp [hp₂], hne, hq₁, hq₂⟩

/-- Decidable primality checker (fuel-based structural recursion so `decide` reduces it). -/
def isPrimeBoolFuel (n k : Nat) : Nat → Bool
  | 0 => true
  | fuel + 1 =>
    if k * k > n then true
    else if n % k == 0 then false
    else isPrimeBoolFuel n (k + 1) fuel

def isPrimeBool (n : Nat) : Bool :=
  if n < 2 then false else isPrimeBoolFuel n 2 n

theorem isPrimeBoolFuel_sound (n : Nat) :
    ∀ fuel k : Nat, 2 ≤ k → n < k + fuel →
    isPrimeBoolFuel n k fuel = true →
    ∀ d : Nat, k ≤ d → d * d ≤ n → ¬ d ∣ n := by
  intro fuel
  induction fuel with
  | zero =>
    intro k hk hlt _ d hkd hdsq
    have hk_le : k ≤ k * k := by
      calc k = k * 1 := (Nat.mul_one k).symm
        _ ≤ k * k := Nat.mul_le_mul_left k (by omega)
    have hdd : k * k ≤ d * d := Nat.mul_le_mul hkd hkd
    omega
  | succ f ih =>
    intro k hk hlt h d hkd hdsq hdvd
    unfold isPrimeBoolFuel at h
    by_cases hgt : k * k > n
    · have : k * k ≤ d * d := Nat.mul_le_mul hkd hkd
      omega
    · simp only [hgt, ↓reduceIte] at h
      by_cases hmod : n % k = 0
      · simp [hmod] at h
      · have hbeq : (n % k == 0) = false := beq_false_of_ne hmod
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hdk : d = k
        · subst hdk; exact hmod (Nat.mod_eq_zero_of_dvd hdvd)
        · exact ih (k + 1) (by omega) (by omega) h d (by omega) hdsq hdvd

theorem isPrime_of_isPrimeBool {n : Nat} (h : isPrimeBool n = true) : IsPrime n := by
  unfold isPrimeBool at h
  by_cases hn : n < 2
  · simp [hn] at h
  · simp [hn] at h
    refine ⟨by omega, ?_⟩
    intro d hdvd
    by_cases hd1 : d = 1
    · exact Or.inl hd1
    · by_cases hdn : d = n
      · exact Or.inr hdn
      · exfalso
        have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdvd (by omega)
        have hd2 : 2 ≤ d := by omega
        rcases hdvd with ⟨q, hq⟩
        have hq_pos : 0 < q := by
          by_cases hq0 : q = 0
          · subst hq0; omega
          · omega
        have hq2 : 2 ≤ q := by
          by_cases hq1 : q = 1
          · subst hq1; simp at hq; exact absurd hq.symm hdn
          · omega
        by_cases hle : d ≤ q
        · have hdsq : d * d ≤ n := by
            calc d * d ≤ d * q := Nat.mul_le_mul_left d hle
              _ = n := hq.symm
          exact isPrimeBoolFuel_sound n n 2 (by omega) (by omega) h d hd2 hdsq ⟨q, hq⟩
        · have hqsq : q * q ≤ n := by
            calc q * q ≤ d * q := Nat.mul_le_mul_right q (by omega)
              _ = n := hq.symm
          exact isPrimeBoolFuel_sound n n 2 (by omega) (by omega) h q hq2 hqsq ⟨d, by rw [hq, Nat.mul_comm]⟩

/-- Smallest divisor `>= k` of `n`. -/
def findDiv (n k : Nat) : Nat :=
  if n ≤ k then n
  else if n % k == 0 then k
  else findDiv n (k + 1)
termination_by n - k

def minFac (n : Nat) : Nat := findDiv n 2

theorem findDiv_spec (n k : Nat) (hk : 2 ≤ k) (hkn : k ≤ n) :
    k ≤ findDiv n k ∧ findDiv n k ≤ n ∧ findDiv n k ∣ n ∧
    ∀ d : Nat, k ≤ d → d < findDiv n k → ¬ d ∣ n := by
  induction hfuel : n - k generalizing k with
  | zero =>
    have hEq : k = n := by omega
    subst hEq
    have hself : findDiv k k = k := by
      unfold findDiv
      simp only [Nat.le_refl, ↓reduceIte]
    refine ⟨by rw [hself]; exact Nat.le_refl _, by rw [hself]; exact Nat.le_refl _,
            by rw [hself]; exact Nat.dvd_refl _, fun d h1 h2 => by rw [hself] at h2; omega⟩
  | succ m ih =>
    unfold findDiv
    have hlt : ¬ n ≤ k := by omega
    simp only [hlt, ↓reduceIte]
    by_cases hmod : n % k = 0
    · simp only [hmod, beq_self_eq_true, ↓reduceIte]
      exact ⟨Nat.le_refl _, hkn, Nat.dvd_of_mod_eq_zero hmod, fun d h1 h2 => by omega⟩
    · have hbeq : (n % k == 0) = false := beq_false_of_ne hmod
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      have hrec := ih (k + 1) (by omega) (by omega) (by omega)
      refine ⟨by omega, hrec.2.1, hrec.2.2.1, ?_⟩
      intro d hkd hdlt hdvd
      by_cases hdk : d = k
      · subst hdk
        exact hmod (Nat.mod_eq_zero_of_dvd hdvd)
      · exact hrec.2.2.2 d (by omega) hdlt hdvd

theorem minFac_ge_two {n : Nat} (hn : 2 ≤ n) : 2 ≤ minFac n :=
  (findDiv_spec n 2 (Nat.le_refl 2) hn).1

theorem minFac_le {n : Nat} (hn : 2 ≤ n) : minFac n ≤ n :=
  (findDiv_spec n 2 (Nat.le_refl 2) hn).2.1

theorem minFac_dvd {n : Nat} (hn : 2 ≤ n) : minFac n ∣ n :=
  (findDiv_spec n 2 (Nat.le_refl 2) hn).2.2.1

theorem minFac_prime {n : Nat} (hn : 2 ≤ n) : IsPrime (minFac n) := by
  have hs := findDiv_spec n 2 (Nat.le_refl 2) hn
  unfold minFac
  refine ⟨hs.1, ?_⟩
  intro d hdvd
  by_cases hd1 : d = 1
  · exact Or.inl hd1
  · by_cases hdp : d = findDiv n 2
    · exact Or.inr hdp
    · exfalso
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdvd (by omega)
      have hd_le : d ≤ findDiv n 2 := Nat.le_of_dvd (by omega) hdvd
      exact hs.2.2.2 d (by omega) (by omega) (Nat.dvd_trans hdvd hs.2.2.1)

/-- Canonical prime factorization list of `n`. -/
def primeFactors (n : Nat) : List Nat :=
  if _h : 2 ≤ n then
    let p := minFac n
    p :: primeFactors (n / p)
  else []
termination_by n
decreasing_by
  have _h2 : 2 ≤ minFac n := minFac_ge_two _h
  exact Nat.div_lt_self (by omega) (by omega)

theorem primeFactors_one : primeFactors 1 = [] := by
  unfold primeFactors; simp

theorem primeFactors_prime (n : Nat) : ∀ p ∈ primeFactors n, IsPrime p := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    unfold primeFactors
    by_cases h : 2 ≤ n
    · simp only [h, ↓reduceDIte]
      intro p hp
      cases List.mem_cons.mp hp with
      | inl heq => subst heq; exact minFac_prime h
      | inr hmem =>
        have hp2 : 2 ≤ minFac n := minFac_ge_two h
        have hlt : n / minFac n < n := Nat.div_lt_self (by omega) (by omega)
        exact ih (n / minFac n) hlt p hmem
    · simp only [h, ↓reduceDIte]
      intro p hp; cases hp

theorem primeFactors_prod (n : Nat) (hn : 1 ≤ n) : (primeFactors n).prod = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    unfold primeFactors
    by_cases h : 2 ≤ n
    · simp only [h, ↓reduceDIte, List.prod_cons]
      have hp2 : 2 ≤ minFac n := minFac_ge_two h
      have hdvd : minFac n ∣ n := minFac_dvd h
      have hdiv_pos : 1 ≤ n / minFac n := by
        have hle : minFac n ≤ n := minFac_le h
        exact Nat.div_pos hle (by omega)
      have hlt : n / minFac n < n := Nat.div_lt_self (by omega) (by omega)
      rw [ih (n / minFac n) hlt hdiv_pos]
      exact Nat.mul_div_cancel' hdvd
    · have : n = 1 := by omega
      subst this
      simp

theorem prime_list_perm_of_prod_eq {L₁ L₂ : List Nat}
    (h₁ : ∀ p ∈ L₁, IsPrime p) (h₂ : ∀ p ∈ L₂, IsPrime p)
    (hprod : L₁.prod = L₂.prod) : List.Perm L₁ L₂ := by
  induction L₁ generalizing L₂ with
  | nil =>
    cases L₂ with
    | nil => exact List.Perm.nil
    | cons q t =>
      simp only [List.prod_nil, List.prod_cons] at hprod
      have hq : 2 ≤ q := (h₂ q (by simp)).two_le
      have ht : 0 < t.prod := list_prod_pos (fun x hx => (h₂ x (by simp [hx])).pos)
      have : 2 ≤ q * t.prod := by
        calc 2 ≤ q * 1 := by omega
          _ ≤ q * t.prod := Nat.mul_le_mul_left q ht
      omega
  | cons p t ih =>
    have hp : IsPrime p := h₁ p (by simp)
    have hpdvd : p ∣ L₂.prod := by
      rw [← hprod, List.prod_cons]
      exact Nat.dvd_mul_right p t.prod
    rcases hp.dvd_prod hpdvd with ⟨q, hq_mem, hpq⟩
    have hq : IsPrime q := h₂ q hq_mem
    have heq : p = q := hp.dvd_prime hq hpq
    subst heq
    have hperm₂ : List.Perm L₂ (p :: L₂.erase p) := List.perm_cons_erase hq_mem
    have hprod₂ : p * t.prod = p * (L₂.erase p).prod := by
      calc p * t.prod = (p :: t).prod := rfl
        _ = L₂.prod := hprod
        _ = (p :: L₂.erase p).prod := perm_prod_eq hperm₂
        _ = p * (L₂.erase p).prod := rfl
    have htprod : t.prod = (L₂.erase p).prod := Nat.eq_of_mul_eq_mul_left hp.pos hprod₂
    have h₂' : ∀ x ∈ L₂.erase p, IsPrime x := fun x hx =>
      h₂ x (hperm₂.symm.subset (by simp [hx]))
    have hih := ih (fun x hx => h₁ x (by simp [hx])) h₂' htprod
    exact (List.Perm.cons p hih).trans hperm₂.symm

theorem primeFactors_mul {x y : Nat} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    List.Perm (primeFactors (x * y)) (primeFactors x ++ primeFactors y) := by
  apply prime_list_perm_of_prod_eq
  · exact primeFactors_prime (x * y)
  · intro p hp
    cases List.mem_append.mp hp with
    | inl h => exact primeFactors_prime x p h
    | inr h => exact primeFactors_prime y p h
  · rw [primeFactors_prod (x * y) (Nat.mul_pos hx hy), List.prod_append,
        primeFactors_prod x hx, primeFactors_prod y hy]

theorem primeFactors_of_prime {p : Nat} (hp : IsPrime p) : primeFactors p = [p] := by
  have hperm : List.Perm (primeFactors p) [p] := by
    apply prime_list_perm_of_prod_eq (primeFactors_prime p)
    · intro q hq; simp at hq; subst hq; exact hp
    · rw [primeFactors_prod p (by have := hp.1; omega)]; simp
  exact List.Perm.eq_singleton hperm

theorem odd_of_primeFactors_odd {m : Nat} (hm : 1 ≤ m) (hodd : m % 2 = 1) :
    ∀ p ∈ primeFactors m, IsPrime p ∧ p % 2 = 1 := by
  intro p hp
  have hprime := primeFactors_prime m p hp
  refine ⟨hprime, ?_⟩
  have hpdvd : p ∣ m := by
    rw [← primeFactors_prod m hm]
    exact list_prod_dvd_of_mem hp
  by_cases hp2 : p % 2 = 0
  · have h2p : 2 ∣ p := Nat.dvd_of_mod_eq_zero hp2
    have h2m : 2 ∣ m := Nat.dvd_trans h2p hpdvd
    omega
  · omega

theorem nodup_of_squarefree {m : Nat} (hm : 1 ≤ m) (hsf : IsSquarefree m) :
    (primeFactors m).Nodup := by
  have hprod : (primeFactors m).prod = m := primeFactors_prod m hm
  have hpr : ∀ p ∈ primeFactors m, IsPrime p := primeFactors_prime m
  suffices ∀ L : List Nat, (∀ p ∈ L, IsPrime p) → L.prod ∣ m → L.Nodup from
    this (primeFactors m) hpr (by rw [hprod]; exact Nat.dvd_refl m)
  intro L hL hLm
  induction L with
  | nil => exact List.nodup_nil
  | cons p t ih =>
    rw [List.nodup_cons]
    refine ⟨?_, ih (fun x hx => hL x (by simp [hx]))
      (Nat.dvd_trans (Nat.dvd_mul_left t.prod p) hLm)⟩
    intro hp_in_t
    have hpt : p ∣ t.prod := list_prod_dvd_of_mem hp_in_t
    have hpp : p * p ∣ p * t.prod := Nat.mul_dvd_mul_left p hpt
    have hppm : p * p ∣ m := Nat.dvd_trans hpp hLm
    exact (hL p (by simp)).ne_one (hsf p hppm)

theorem squarefree_of_nodup_primes {P : List Nat} (hnd : P.Nodup)
    (hp : ∀ p ∈ P, IsPrime p) : IsSquarefree P.prod := by
  intro d hdvd
  by_cases hd1 : d = 1
  · exact hd1
  · exfalso
    have hd_pos : 0 < d := by
      have hpos : 0 < P.prod := list_prod_pos (fun x hx => (hp x hx).pos)
      have hdd : 0 < d * d := Nat.pos_of_dvd_of_pos hdvd hpos
      by_cases h0 : d = 0
      · subst h0; simp at hdd
      · omega
    have hd2 : 2 ≤ d := by omega
    let q := minFac d
    have hq : IsPrime q := minFac_prime hd2
    have hqd : q ∣ d := minFac_dvd hd2
    have hqq : q * q ∣ P.prod := Nat.dvd_trans (Nat.mul_dvd_mul hqd hqd) hdvd
    have hq_in : q ∈ P := by
      have hqP : q ∣ P.prod := Nat.dvd_trans (Nat.dvd_mul_right q q) hqq
      rcases hq.dvd_prod hqP with ⟨p, hpP, hqp⟩
      rw [hq.dvd_prime (hp p hpP) hqp]; exact hpP
    have hperm : List.Perm P (q :: P.erase q) := List.perm_cons_erase hq_in
    have hnd' : (q :: P.erase q).Nodup := (List.Perm.nodup_iff hperm).mp hnd
    have hq_not_e : q ∉ P.erase q := (List.nodup_cons.mp hnd').1
    rw [perm_prod_eq hperm, List.prod_cons] at hqq
    have hqe : q ∣ (P.erase q).prod := (Nat.mul_dvd_mul_iff_left hq.pos).mp hqq
    rcases hq.dvd_prod hqe with ⟨p, hpE, hqp⟩
    have hpP : p ∈ P := hperm.symm.subset (by simp [hpE])
    have heq : q = p := hq.dvd_prime (hp p hpP) hqp
    exact hq_not_e (heq ▸ hpE)



/-! ## Section 2: Exact Sum-of-Unitary-Divisors `sigma*` and Flat Multiplicativity -/

theorem mem_unitaryDivisors {n d : Nat} (hn : 0 < n) :
    d ∈ unitaryDivisors n ↔ 0 < d ∧ d ∣ n ∧ Nat.gcd d (n / d) = 1 := by
  unfold unitaryDivisors
  simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
  constructor
  · intro ⟨_, h⟩; exact h
  · intro ⟨hd0, hdvd, hg⟩
    exact ⟨Nat.lt_succ_of_le (Nat.le_of_dvd hn hdvd), hd0, hdvd, hg⟩

theorem unitaryDivisors_nodup (n : Nat) : (unitaryDivisors n).Nodup := by
  unfold unitaryDivisors
  exact nodup_filter _ List.nodup_range

theorem isPrime_two : IsPrime 2 := isPrime_of_isPrimeBool (by decide)

theorem gcd_eq_one_of_coprime_left {a b c : Nat} (hab : Nat.gcd a b = 1) (hac : Nat.gcd a c = 1) :
    Nat.gcd a (b * c) = 1 := by
  by_cases hg : Nat.gcd a (b * c) = 1
  · exact hg
  · exfalso
    have hpos : 0 < Nat.gcd a (b * c) := by
      by_cases h0 : Nat.gcd a (b * c) = 0
      · have ha0 : a = 0 := Nat.eq_zero_of_gcd_eq_zero_left h0
        have hb0 : b = 1 := by simpa [ha0] using hab
        have hc0 : c = 1 := by simpa [ha0] using hac
        have hbc0 : b * c = 0 := Nat.eq_zero_of_gcd_eq_zero_right h0
        rw [hb0, hc0] at hbc0; omega
      · omega
    have hge2 : 2 ≤ Nat.gcd a (b * c) := by omega
    have hp : IsPrime (minFac (Nat.gcd a (b * c))) := minFac_prime hge2
    have hpa : minFac (Nat.gcd a (b * c)) ∣ a :=
      Nat.dvd_trans (minFac_dvd hge2) (Nat.gcd_dvd_left a (b * c))
    have hpbc : minFac (Nat.gcd a (b * c)) ∣ b * c :=
      Nat.dvd_trans (minFac_dvd hge2) (Nat.gcd_dvd_right a (b * c))
    rcases hp.dvd_mul hpbc with hpb | hpc
    · have hgd : minFac (Nat.gcd a (b * c)) ∣ Nat.gcd a b := Nat.dvd_gcd hpa hpb
      rw [hab] at hgd
      have := Nat.le_of_dvd (by omega) hgd; have := hp.two_le; omega
    · have hgd : minFac (Nat.gcd a (b * c)) ∣ Nat.gcd a c := Nat.dvd_gcd hpa hpc
      rw [hac] at hgd
      have := Nat.le_of_dvd (by omega) hgd; have := hp.two_le; omega

theorem gcd_mul_eq_one_iff {a b c : Nat} (hac : Nat.gcd a c = 1) :
    Nat.gcd (a * b) c = 1 ↔ Nat.gcd b c = 1 := by
  constructor
  · intro h
    have hd : Nat.gcd b c ∣ Nat.gcd (a * b) c :=
      Nat.dvd_gcd (Nat.dvd_trans (Nat.gcd_dvd_left b c) (Nat.dvd_mul_left b a)) (Nat.gcd_dvd_right b c)
    rw [h] at hd
    exact Nat.dvd_one.mp hd
  · intro hbc
    rw [Nat.gcd_comm]
    exact gcd_eq_one_of_coprime_left (by rw [Nat.gcd_comm]; exact hac) (by rw [Nat.gcd_comm]; exact hbc)

theorem gcd_prime_eq_one_of_not_dvd {p x : Nat} (hp : IsPrime p) (hnd : ¬ p ∣ x) :
    Nat.gcd p x = 1 := by
  rcases hp.2 (Nat.gcd p x) (Nat.gcd_dvd_left p x) with h | h
  · exact h
  · exact absurd (h ▸ Nat.gcd_dvd_right p x) hnd

theorem sigmaStar_one : sigmaStar 1 = 1 := by
  unfold sigmaStar unitaryDivisors
  decide

theorem sigmaStar_pow_two_pos {a : Nat} (ha : 1 ≤ a) : sigmaStar (2 ^ a) = 2 ^ a + 1 := by
  have hpos : 0 < 2 ^ a := Nat.pow_pos (by omega)
  have hgt1 : 1 < 2 ^ a := by
    calc 1 < 2 ^ 1 := by decide
      _ ≤ 2 ^ a := Nat.pow_le_pow_right (by omega) ha
  have hnd_rhs : ([1, 2 ^ a] : List Nat).Nodup :=
    List.nodup_cons.mpr ⟨by simp; omega, nodup_singleton _⟩
  have hperm : List.Perm (unitaryDivisors (2 ^ a)) [1, 2 ^ a] := by
    apply perm_of_nodup_iff (unitaryDivisors_nodup _) hnd_rhs
    intro d
    rw [mem_unitaryDivisors hpos]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · intro ⟨hd0, hdvd, hgcd⟩
      by_cases h1 : d = 1
      · exact Or.inl h1
      · by_cases heq : d = 2 ^ a
        · exact Or.inr heq
        · exfalso
          have hd2 : 2 ≤ d := by omega
          rcases hdvd with ⟨q, hq⟩
          have hq_eq : 2 ^ a / d = q := by
            rw [hq, Nat.mul_div_cancel_left q hd0]
          rw [hq_eq] at hgcd
          have hq2 : 2 ≤ q := by
            by_cases hq0 : q = 0
            · subst hq0; simp at hq
            · by_cases hq1 : q = 1
              · subst hq1; simp at hq; exact absurd hq.symm heq
              · omega
          have hp1 : IsPrime (minFac d) := minFac_prime hd2
          have hp2 : IsPrime (minFac q) := minFac_prime hq2
          have h2d : 2 ∣ d := by
            have hm := hp1.dvd_prime isPrime_two (hp1.dvd_pow (Nat.dvd_trans (minFac_dvd hd2) ⟨q, hq⟩))
            exact hm ▸ minFac_dvd hd2
          have h2q : 2 ∣ q := by
            have hm := hp2.dvd_prime isPrime_two (hp2.dvd_pow (Nat.dvd_trans (minFac_dvd hq2) ⟨d, by rw [hq, Nat.mul_comm]⟩))
            exact hm ▸ minFac_dvd hq2
          have h2g : 2 ∣ Nat.gcd d q := Nat.dvd_gcd h2d h2q
          rw [hgcd] at h2g; omega
    · intro h
      rcases h with rfl | rfl
      · exact ⟨by omega, Nat.one_dvd _, by simp⟩
      · exact ⟨hpos, Nat.dvd_refl _, by rw [Nat.div_self hpos]; simp⟩
  unfold sigmaStar
  rw [perm_sum_eq hperm]
  simp [List.sum_cons]; omega

theorem sigmaStar_mul_prime {p x : Nat} (hp : IsPrime p) (hndiv : ¬ p ∣ x) (hx : 0 < x) :
    sigmaStar (p * x) = (p + 1) * sigmaStar x := by
  have hpx : 0 < p * x := Nat.mul_pos hp.pos hx
  have hmap_nd : ((unitaryDivisors x).map (fun e => p * e)).Nodup := by
    apply nodup_map_on _ (unitaryDivisors_nodup x)
    intro a _ b _ hab
    exact Nat.eq_of_mul_eq_mul_left hp.pos hab
  have hdisj : ∀ d ∈ unitaryDivisors x, d ∉ (unitaryDivisors x).map (fun e => p * e) := by
    intro d hd hmem
    rcases List.mem_map.mp hmem with ⟨e, _, rfl⟩
    have hdx : p * e ∣ x := ((mem_unitaryDivisors hx).mp hd).2.1
    exact hndiv (Nat.dvd_trans (Nat.dvd_mul_right p e) hdx)
  have hrhs_nd : (unitaryDivisors x ++ (unitaryDivisors x).map (fun e => p * e)).Nodup :=
    List.nodup_append.mpr ⟨unitaryDivisors_nodup x, hmap_nd, fun a ha b hb hab => by
      subst hab; exact hdisj a ha hb⟩
  have hperm : List.Perm (unitaryDivisors (p * x))
      (unitaryDivisors x ++ (unitaryDivisors x).map (fun e => p * e)) := by
    apply perm_of_nodup_iff (unitaryDivisors_nodup _) hrhs_nd
    intro d
    rw [mem_unitaryDivisors hpx, List.mem_append, mem_unitaryDivisors hx, List.mem_map]
    constructor
    · intro ⟨hd0, hdvd, hgcd⟩
      by_cases hpd : p ∣ d
      · right
        rcases hpd with ⟨e, rfl⟩
        have he0 : 0 < e := by
          by_cases h0 : e = 0
          · subst h0; simp at hd0
          · omega
        have hex : e ∣ x := (Nat.mul_dvd_mul_iff_left hp.pos).mp hdvd
        have hdiv_eq : (p * x) / (p * e) = x / e := by
          rcases hex with ⟨q, hq⟩
          rw [hq, ← Nat.mul_assoc, Nat.mul_div_cancel_left q (Nat.mul_pos hp.pos he0),
              Nat.mul_div_cancel_left q he0]
        rw [hdiv_eq] at hgcd
        have hnd_xe : ¬ p ∣ x / e := by
          intro hpxe
          rcases hex with ⟨q, hq⟩
          rw [hq, Nat.mul_div_cancel_left q he0] at hpxe
          exact hndiv (by rw [hq]; exact Nat.dvd_trans hpxe (Nat.dvd_mul_left q e))
        have hgpe : Nat.gcd p (x / e) = 1 := gcd_prime_eq_one_of_not_dvd hp hnd_xe
        have hgex : Nat.gcd e (x / e) = 1 := (gcd_mul_eq_one_iff hgpe).mp hgcd
        exact ⟨e, (mem_unitaryDivisors hx).mpr ⟨he0, hex, hgex⟩, rfl⟩
      · left
        have hdx : d ∣ x := dvd_mul_cancel_prime hp hpd hdvd
        have hdiv_eq : (p * x) / d = p * (x / d) := by
          rcases hdx with ⟨q, hq⟩
          rw [hq, Nat.mul_left_comm, Nat.mul_div_cancel_left (p * q) hd0,
              Nat.mul_div_cancel_left q hd0]
        rw [hdiv_eq, Nat.gcd_comm] at hgcd
        have hgpd : Nat.gcd p d = 1 := gcd_prime_eq_one_of_not_dvd hp hpd
        have hgdx : Nat.gcd d (x / d) = 1 := by
          rw [Nat.gcd_comm]
          exact (gcd_mul_eq_one_iff hgpd).mp hgcd
        exact ⟨hd0, hdx, hgdx⟩
    · intro h
      rcases h with ⟨hd0, hdx, hgdx⟩ | ⟨e, he, rfl⟩
      · have hnd_pd : ¬ p ∣ d := fun hpd => hndiv (Nat.dvd_trans hpd hdx)
        have hdiv_eq : (p * x) / d = p * (x / d) := by
          rcases hdx with ⟨q, hq⟩
          rw [hq, Nat.mul_left_comm, Nat.mul_div_cancel_left (p * q) hd0,
              Nat.mul_div_cancel_left q hd0]
        refine ⟨hd0, Nat.dvd_trans hdx (Nat.dvd_mul_left x p), ?_⟩
        rw [hdiv_eq, Nat.gcd_comm]
        exact (gcd_mul_eq_one_iff (gcd_prime_eq_one_of_not_dvd hp hnd_pd)).mpr
          (by rw [Nat.gcd_comm]; exact hgdx)
      · have ⟨he0, hex, hgex⟩ := (mem_unitaryDivisors hx).mp he
        have hdiv_eq : (p * x) / (p * e) = x / e := by
          rcases hex with ⟨q, hq⟩
          rw [hq, ← Nat.mul_assoc, Nat.mul_div_cancel_left q (Nat.mul_pos hp.pos he0),
              Nat.mul_div_cancel_left q he0]
        have hnd_xe : ¬ p ∣ x / e := by
          intro hpxe
          rcases hex with ⟨q, hq⟩
          rw [hq, Nat.mul_div_cancel_left q he0] at hpxe
          exact hndiv (by rw [hq]; exact Nat.dvd_trans hpxe (Nat.dvd_mul_left q e))
        refine ⟨Nat.mul_pos hp.pos he0, Nat.mul_dvd_mul_left p hex, ?_⟩
        rw [hdiv_eq]
        exact (gcd_mul_eq_one_iff (gcd_prime_eq_one_of_not_dvd hp hnd_xe)).mpr hgex
  unfold sigmaStar
  rw [perm_sum_eq hperm, List.sum_append, list_map_sum_mul]
  rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]

theorem sigmaStar_flat_pos {a : Nat} (ha : 1 ≤ a) (P : List Nat) (hnd : P.Nodup)
    (hp : ∀ p ∈ P, IsPrime p ∧ p % 2 = 1) :
    sigmaStar (2 ^ a * P.prod) = (2 ^ a + 1) * (P.map (· + 1)).prod := by
  induction P with
  | nil =>
    simp only [List.prod_nil, Nat.mul_one, List.map_nil]
    exact sigmaStar_pow_two_pos ha
  | cons p t ih =>
    have hp_not_t : p ∉ t := (List.nodup_cons.mp hnd).1
    have ht_nd : t.Nodup := (List.nodup_cons.mp hnd).2
    have hpp : IsPrime p := (hp p (by simp)).1
    have hp_odd : p % 2 = 1 := (hp p (by simp)).2
    have ht_pr : ∀ q ∈ t, IsPrime q ∧ q % 2 = 1 := fun q hq => hp q (by simp [hq])
    have hndiv : ¬ p ∣ 2 ^ a * t.prod := by
      intro hdvd
      rcases hpp.dvd_mul hdvd with h2a | ht
      · have hp2 : p ∣ 2 := hpp.dvd_pow h2a
        have heq : p = 2 := hpp.dvd_prime isPrime_two hp2
        omega
      · rcases hpp.dvd_prod ht with ⟨q, hqt, hpq⟩
        have heq : p = q := hpp.dvd_prime (ht_pr q hqt).1 hpq
        exact hp_not_t (heq ▸ hqt)
    have hpos : 0 < 2 ^ a * t.prod :=
      Nat.mul_pos (Nat.pow_pos (by omega)) (list_prod_pos (fun q hq => (ht_pr q hq).1.pos))
    have hrew : 2 ^ a * (p :: t).prod = p * (2 ^ a * t.prod) := by
      simp only [List.prod_cons]; rw [Nat.mul_left_comm]
    rw [hrew, sigmaStar_mul_prime hpp hndiv hpos, ih ht_nd ht_pr]
    simp only [List.map_cons, List.prod_cons]
    rw [Nat.mul_left_comm]

theorem sigmaStar_flat_zero (P : List Nat) (hnd : P.Nodup)
    (hp : ∀ p ∈ P, IsPrime p ∧ p % 2 = 1) :
    sigmaStar P.prod = (P.map (· + 1)).prod := by
  induction P with
  | nil =>
    simp only [List.prod_nil, List.map_nil]
    exact sigmaStar_one
  | cons p t ih =>
    have hp_not_t : p ∉ t := (List.nodup_cons.mp hnd).1
    have ht_nd : t.Nodup := (List.nodup_cons.mp hnd).2
    have hpp : IsPrime p := (hp p (by simp)).1
    have ht_pr : ∀ q ∈ t, IsPrime q ∧ q % 2 = 1 := fun q hq => hp q (by simp [hq])
    have hndiv : ¬ p ∣ t.prod := by
      intro ht
      rcases hpp.dvd_prod ht with ⟨q, hqt, hpq⟩
      have heq : p = q := hpp.dvd_prime (ht_pr q hqt).1 hpq
      exact hp_not_t (heq ▸ hqt)
    have hpos : 0 < t.prod := list_prod_pos (fun q hq => (ht_pr q hq).1.pos)
    simp only [List.prod_cons, List.map_cons]
    rw [sigmaStar_mul_prime hpp hndiv hpos, ih ht_nd ht_pr]

/-! ## Section 3: The Completely Multiplicative Operator `F` and Lemma 1 -/

/-- Value of `F` on a prime: `F(2) = 2`, `F(q) = q - 1` for odd primes `q`. -/
def FPrime (p : Nat) : Nat :=
  if p = 2 then 2 else p - 1

/-- Completely multiplicative operator `F`. -/
def F (n : Nat) : Nat :=
  ((primeFactors n).map FPrime).prod

theorem FPrime_ge_two {p : Nat} (hp : IsPrime p) : 2 ≤ FPrime p := by
  unfold FPrime
  split
  · omega
  · have := hp.two_le; omega

theorem F_one : F 1 = 1 := by
  unfold F; rw [primeFactors_one]; rfl

theorem F_prime_eq {p : Nat} (hp : IsPrime p) : F p = FPrime p := by
  unfold F; rw [primeFactors_of_prime hp]; simp

theorem F_two : F 2 = 2 := by
  rw [F_prime_eq isPrime_two]; rfl

theorem F_odd_prime {p : Nat} (hp : IsPrime p) (hodd : p % 2 = 1) : F p = p - 1 := by
  rw [F_prime_eq hp]; unfold FPrime
  have : p ≠ 2 := by omega
  simp [this]

theorem F_pos {n : Nat} (_hn : 1 ≤ n) : 0 < F n := by
  unfold F
  apply list_prod_pos
  intro x hx
  rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
  have := FPrime_ge_two (primeFactors_prime n p hp)
  omega

theorem F_mul {x y : Nat} (hx : 1 ≤ x) (hy : 1 ≤ y) : F (x * y) = F x * F y := by
  unfold F
  have hperm := (primeFactors_mul hx hy).map FPrime
  rw [perm_prod_eq hperm, List.map_append, List.prod_append]

theorem F_pow (x k : Nat) (hx : 1 ≤ x) : F (x ^ k) = (F x) ^ k := by
  induction k with
  | zero => simp [F_one]
  | succ m ih =>
    rw [Nat.pow_succ, F_mul (Nat.pow_pos hx) hx, ih, Nat.pow_succ]

theorem F_pow_two (t : Nat) : F (2 ^ t) = 2 ^ t := by
  rw [F_pow 2 t (by omega), F_two]

theorem F_list_prod {L : List Nat} (hL : ∀ x ∈ L, 1 ≤ x) :
    F L.prod = (L.map F).prod := by
  induction L with
  | nil => simp [F_one]
  | cons a t ih =>
    simp only [List.prod_cons, List.map_cons]
    have ha : 1 ≤ a := hL a (by simp)
    have ht : 1 ≤ t.prod := list_prod_pos (fun x hx => hL x (by simp [hx]))
    rw [F_mul ha ht, ih (fun x hx => hL x (by simp [hx]))]

/-- Lemma 1(1a): For every odd `x >= 1`, `F(x) <= x`. -/
theorem F_odd_le {x : Nat} (hx : 1 ≤ x) (hodd : x % 2 = 1) : F x ≤ x := by
  have hpr := odd_of_primeFactors_odd hx hodd
  have hgen : ∀ L : List Nat, (∀ p ∈ L, IsPrime p ∧ p % 2 = 1) → (L.map FPrime).prod ≤ L.prod := by
    intro L hL
    induction L with
    | nil => simp
    | cons p t ih =>
      simp only [List.map_cons, List.prod_cons]
      have hfp : FPrime p ≤ p := by
        unfold FPrime
        split <;> omega
      exact Nat.mul_le_mul hfp (ih (fun q hq => hL q (by simp [hq])))
  unfold F
  calc ((primeFactors x).map FPrime).prod ≤ (primeFactors x).prod := hgen (primeFactors x) hpr
    _ = x := primeFactors_prod x hx

/-- Lemma 1(1b): For every odd `x >= 3`, `F(x) <= x - 1`. -/
theorem F_odd_le_sub_one {x : Nat} (hx : 3 ≤ x) (hodd : x % 2 = 1) : F x ≤ x - 1 := by
  have h2 : 2 ≤ x := by omega
  let q := minFac x
  have hq : IsPrime q := minFac_prime h2
  have hqx : q ∣ x := minFac_dvd h2
  rcases hqx with ⟨c, hc⟩
  have hc_pos : 1 ≤ c := by
    by_cases h0 : c = 0
    · subst h0; omega
    · omega
  have hq_odd : q % 2 = 1 := by
    by_cases hq2 : q % 2 = 0
    · have : 2 ∣ x := Nat.dvd_trans (Nat.dvd_of_mod_eq_zero hq2) ⟨c, hc⟩
      omega
    · omega
  have hc_odd : c % 2 = 1 := by
    by_cases hc2 : c % 2 = 0
    · have : 2 ∣ x := Nat.dvd_trans (Nat.dvd_of_mod_eq_zero hc2) ⟨q, by rw [hc, Nat.mul_comm]⟩
      omega
    · omega
  rw [hc, F_mul hq.pos hc_pos, F_odd_prime hq hq_odd]
  have hFc : F c ≤ c := F_odd_le hc_pos hc_odd
  have hmul : (q - 1) * F c ≤ (q - 1) * c := Nat.mul_le_mul_left (q - 1) hFc
  have hsub : (q - 1) * c = q * c - c := Nat.sub_mul q 1 c |>.trans (by simp)
  have hq2 : 2 ≤ q := hq.two_le
  have hqc : c ≤ q * c := by
    calc c = 1 * c := (Nat.one_mul c).symm
      _ ≤ q * c := Nat.mul_le_mul_right c (by omega)
  omega

/-- Extract powers of 2: `x = 2^(v2 x) * oddPart x` with `oddPart x` odd. -/
def v2 (x : Nat) : Nat :=
  if h : 0 < x ∧ x % 2 = 0 then 1 + v2 (x / 2) else 0
termination_by x

def oddPart (x : Nat) : Nat :=
  if h : 0 < x ∧ x % 2 = 0 then oddPart (x / 2) else x
termination_by x

theorem two_pow_v2_mul_oddPart (x : Nat) : 2 ^ v2 x * oddPart x = x := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    unfold v2 oddPart
    by_cases h : 0 < x ∧ x % 2 = 0
    · simp only [h]
      have hlt : x / 2 < x := Nat.div_lt_self h.1 (by omega)
      have hrec := ih (x / 2) hlt
      calc 2 ^ (1 + v2 (x / 2)) * oddPart (x / 2)
          = 2 * (2 ^ v2 (x / 2) * oddPart (x / 2)) := by
            rw [Nat.pow_add, Nat.pow_one, Nat.mul_assoc]
        _ = 2 * (x / 2) := by rw [hrec]
        _ = x := by omega
    · simp only [h, ↓reduceDIte, Nat.pow_zero, Nat.one_mul]

theorem oddPart_odd {x : Nat} (hx : 0 < x) : oddPart x % 2 = 1 := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    unfold oddPart
    by_cases h : 0 < x ∧ x % 2 = 0
    · simp only [h]
      exact ih (x / 2) (Nat.div_lt_self h.1 (by omega)) (by omega)
    · simp only [h, ↓reduceDIte]; omega

theorem oddPart_pos {x : Nat} (hx : 0 < x) : 1 ≤ oddPart x := by
  have := oddPart_odd hx; omega

theorem F_le_self {x : Nat} (hx : 1 ≤ x) : F x ≤ x := by
  have hfac := two_pow_v2_mul_oddPart x
  have hu : 1 ≤ oddPart x := oddPart_pos hx
  have hu_odd : oddPart x % 2 = 1 := oddPart_odd hx
  rw [← hfac, F_mul (Nat.pow_pos (by omega)) hu, F_pow_two]
  exact Nat.mul_le_mul_left _ (F_odd_le hu hu_odd)

/-- Lemma 1(2) for a single odd prime divisor `q | x`. -/
theorem F_dvd_drop_one {q x : Nat} (hq : IsPrime q) (hq_odd : q % 2 = 1)
    (hdvd : q ∣ x) (hx : 1 ≤ x) : q * F x ≤ (q - 1) * x := by
  rcases hdvd with ⟨y, rfl⟩
  have hy : 1 ≤ y := by
    by_cases h0 : y = 0
    · subst h0; simp at hx
    · omega
  rw [F_mul hq.pos hy, F_odd_prime hq hq_odd]
  have hFy : F y ≤ y := F_le_self hy
  calc q * ((q - 1) * F y) = (q - 1) * (q * F y) := by rw [Nat.mul_left_comm]
    _ ≤ (q - 1) * (q * y) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hFy)

/-- Lemma 1(2) for a squared odd prime divisor `q^2 | x`. -/
theorem F_dvd_drop_sq {q x : Nat} (hq : IsPrime q) (hq_odd : q % 2 = 1)
    (hdvd : q * q ∣ x) (hx : 1 ≤ x) : q * q * F x ≤ (q - 1) * (q - 1) * x := by
  rcases hdvd with ⟨y, rfl⟩
  have hy : 1 ≤ y := by
    by_cases h0 : y = 0
    · subst h0; simp at hx
    · omega
  rw [F_mul (Nat.mul_pos hq.pos hq.pos) hy, F_mul hq.pos hq.pos, F_odd_prime hq hq_odd]
  have hFy : F y ≤ y := F_le_self hy
  calc q * q * ((q - 1) * (q - 1) * F y)
      = (q - 1) * (q - 1) * (q * q * F y) := by rw [Nat.mul_left_comm]
    _ ≤ (q - 1) * (q - 1) * (q * q * y) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hFy)

/-- Lemma 1(2) for two distinct odd prime divisors `q1 | x`, `q2 | x`. -/
theorem F_dvd_drop_two {q₁ q₂ x : Nat} (hq₁ : IsPrime q₁) (hodd₁ : q₁ % 2 = 1)
    (hq₂ : IsPrime q₂) (hodd₂ : q₂ % 2 = 1) (hne : q₁ ≠ q₂)
    (hd₁ : q₁ ∣ x) (hd₂ : q₂ ∣ x) (hx : 1 ≤ x) :
    q₁ * q₂ * F x ≤ (q₁ - 1) * (q₂ - 1) * x := by
  rcases hd₁ with ⟨y, rfl⟩
  have hq₂y : q₂ ∣ y := by
    rcases hq₂.dvd_mul hd₂ with h1 | h2
    · exact absurd (hq₂.dvd_prime hq₁ h1).symm hne
    · exact h2
  rcases hq₂y with ⟨z, rfl⟩
  have hz : 1 ≤ z := by
    by_cases h0 : z = 0
    · subst h0; simp at hx
    · omega
  have hmul_eq : q₁ * (q₂ * z) = q₁ * q₂ * z := (Nat.mul_assoc q₁ q₂ z).symm
  rw [hmul_eq, F_mul (Nat.mul_pos hq₁.pos hq₂.pos) hz, F_mul hq₁.pos hq₂.pos,
      F_odd_prime hq₁ hodd₁, F_odd_prime hq₂ hodd₂]
  have hFz : F z ≤ z := F_le_self hz
  calc q₁ * q₂ * ((q₁ - 1) * (q₂ - 1) * F z)
      = (q₁ - 1) * (q₂ - 1) * (q₁ * q₂ * F z) := by rw [Nat.mul_left_comm]
    _ ≤ (q₁ - 1) * (q₂ - 1) * (q₁ * q₂ * z) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hFz)

/-- Decidable check for Mersenne shape `p + 1 = 2^t`. -/
def isMersenneBool (p : Nat) : Bool :=
  oddPart (p + 1) == 1

theorem odd_prime_v2_succ_pos {p : Nat} (hodd : p % 2 = 1) : 1 ≤ v2 (p + 1) := by
  rw [v2]
  split
  · omega
  · exfalso; omega

/-- Lemma 1(3): Non-Mersenne odd primes satisfy `F(p + 1) <= p - 1` (i.e., `rho(p) <= 1`). -/
theorem F_non_mersenne_le {p : Nat} (_hp : IsPrime p) (hodd : p % 2 = 1)
    (hnm : isMersenneBool p = false) : F (p + 1) ≤ p - 1 := by
  have hpos : 0 < p + 1 := by omega
  have hfac := two_pow_v2_mul_oddPart (p + 1)
  have hu_odd := oddPart_odd hpos
  have hu_ne1 : oddPart (p + 1) ≠ 1 := by
    unfold isMersenneBool at hnm
    exact ne_of_beq_false hnm
  have hu3 : 3 ≤ oddPart (p + 1) := by omega
  have ht1 : 1 ≤ v2 (p + 1) := odd_prime_v2_succ_pos hodd
  have h2t : 2 ≤ 2 ^ v2 (p + 1) := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ v2 (p + 1) := Nat.pow_le_pow_right (by omega) ht1
  have hFu : F (oddPart (p + 1)) ≤ oddPart (p + 1) - 1 := F_odd_le_sub_one hu3 hu_odd
  rw [← hfac, F_mul (Nat.pow_pos (by omega)) (by omega), F_pow_two]
  have h1 : 2 ^ v2 (p + 1) * F (oddPart (p + 1)) ≤ 2 ^ v2 (p + 1) * (oddPart (p + 1) - 1) :=
    Nat.mul_le_mul_left _ hFu
  have h2 : 2 ^ v2 (p + 1) * (oddPart (p + 1) - 1) = p + 1 - 2 ^ v2 (p + 1) := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_one, hfac]
  omega

/-- Any odd prime dividing `p + 1` makes `p` non-Mersenne. -/
theorem non_mersenne_of_odd_prime_dvd {p q : Nat} (hq : IsPrime q) (hq_odd : q % 2 = 1)
    (hdvd : q ∣ p + 1) : isMersenneBool p = false := by
  unfold isMersenneBool
  apply beq_false_of_ne
  intro hu1
  have hfac := two_pow_v2_mul_oddPart (p + 1)
  rw [hu1, Nat.mul_one] at hfac
  rw [← hfac] at hdvd
  have hq2 : q ∣ 2 := hq.dvd_pow hdvd
  have heq : q = 2 := hq.dvd_prime isPrime_two hq2
  omega

/-- Lemma 1(4) master dichotomy: for odd prime `q | p + 1`, either `w >= 3`
    (giving `q * F(p + 1) < (q - 1) * (p - 1)`) or `w = 1` (`p + 1 = 2^t * q`). -/
theorem cap_general {q p : Nat} (hq : IsPrime q) (hq_odd : q % 2 = 1)
    (hp : IsPrime p) (hp_odd : p % 2 = 1) (hdvd : q ∣ p + 1) :
    q * F (p + 1) < (q - 1) * (p - 1) ∨
    ∃ t : Nat, 1 ≤ t ∧ p + 1 = 2 ^ t * q ∧ F (p + 1) = 2 ^ t * (q - 1) := by
  have hpos : 0 < p + 1 := by omega
  have hfac := two_pow_v2_mul_oddPart (p + 1)
  have ht1 : 1 ≤ v2 (p + 1) := odd_prime_v2_succ_pos hp_odd
  have hu_odd := oddPart_odd hpos
  generalize ht_eq : v2 (p + 1) = t at hfac ht1
  generalize hu_eq : oddPart (p + 1) = u at hfac hu_odd
  have hq_u : q ∣ u := by
    rw [← hfac] at hdvd
    rcases hq.dvd_mul hdvd with h2t | hu
    · have := hq.dvd_prime isPrime_two (hq.dvd_pow h2t); omega
    · exact hu
  rcases hq_u with ⟨w, hw⟩
  have hw_odd : w % 2 = 1 := by
    by_cases h2w : w % 2 = 0
    · have : 2 ∣ u := Nat.dvd_trans (Nat.dvd_of_mod_eq_zero h2w) ⟨q, by rw [hw, Nat.mul_comm]⟩
      omega
    · omega
  have hw_pos : 1 ≤ w := by omega
  by_cases hw1 : w = 1
  · right
    refine ⟨t, ht1, ?_, ?_⟩
    · rw [← hfac, hw, hw1, Nat.mul_one]
    · rw [← hfac, hw, hw1, Nat.mul_one, F_mul (Nat.pow_pos (by omega)) hq.pos,
          F_pow_two, F_odd_prime hq hq_odd]
  · left
    have hw3 : 3 ≤ w := by omega
    have hFw : F w ≤ w - 1 := F_odd_le_sub_one hw3 hw_odd
    have hF_eq : F (p + 1) = 2 ^ t * (q - 1) * F w := by
      rw [← hfac, hw, F_mul (Nat.pow_pos (by omega)) (Nat.mul_pos hq.pos hw_pos),
          F_mul hq.pos hw_pos, F_pow_two, F_odd_prime hq hq_odd, Nat.mul_assoc]
    have h2tq : 6 ≤ 2 ^ t * q := by
      have h2 : 2 ≤ 2 ^ t := by
        calc 2 = 2 ^ 1 := rfl
          _ ≤ 2 ^ t := Nat.pow_le_pow_right (by omega) ht1
      have hq3 : 3 ≤ q := by have := hq.two_le; omega
      exact Nat.mul_le_mul h2 hq3
    have hstep1 : q * F (p + 1) ≤ (q - 1) * (2 ^ t * q * (w - 1)) := by
      rw [hF_eq]
      calc q * (2 ^ t * (q - 1) * F w)
          = (q - 1) * (2 ^ t * q * F w) := by
            simp only [Nat.mul_assoc, Nat.mul_left_comm]
        _ ≤ (q - 1) * (2 ^ t * q * (w - 1)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hFw)
    have hstep2 : 2 ^ t * q * (w - 1) = p + 1 - 2 ^ t * q := by
      rw [Nat.mul_sub_left_distrib, Nat.mul_one, Nat.mul_assoc, ← hw, hfac]
    have hq_sub_pos : 0 < q - 1 := by have := hq.two_le; omega
    have hlt : p + 1 - 2 ^ t * q < p - 1 := by
      have hp3 : 3 ≤ p := by have := hp.two_le; omega
      omega
    calc q * F (p + 1)
        ≤ (q - 1) * (p + 1 - 2 ^ t * q) := by rwa [← hstep2]
      _ < (q - 1) * (p - 1) := Nat.mul_lt_mul_of_pos_left hlt hq_sub_pos

/-- Concrete small prime proofs. -/
theorem isPrime_3 : IsPrime 3 := isPrime_of_isPrimeBool (by decide)
theorem isPrime_5 : IsPrime 5 := isPrime_of_isPrimeBool (by decide)
theorem isPrime_7 : IsPrime 7 := isPrime_of_isPrimeBool (by decide)
theorem isPrime_11 : IsPrime 11 := isPrime_of_isPrimeBool (by decide)
theorem isPrime_13 : IsPrime 13 := isPrime_of_isPrimeBool (by decide)
theorem isPrime_19 : IsPrime 19 := isPrime_of_isPrimeBool (by decide)
theorem isPrime_23 : IsPrime 23 := isPrime_of_isPrimeBool (by decide)
theorem isPrime_31 : IsPrime 31 := isPrime_of_isPrimeBool (by decide)
theorem isPrime_47 : IsPrime 47 := isPrime_of_isPrimeBool (by decide)
theorem isPrime_151 : IsPrime 151 := isPrime_of_isPrimeBool (by decide)

/-- Lemma 1(4) Cap for `5 | p + 1`: `rho(p) <= 8/9` always. -/
theorem cap_5 {p : Nat} (hp : IsPrime p) (hp_odd : p % 2 = 1) (hd : 5 ∣ p + 1) :
    9 * F (p + 1) ≤ 8 * (p - 1) := by
  rcases cap_general isPrime_5 (by decide) hp hp_odd hd with hlt | ⟨t, ht1, hp1, hFp⟩
  · omega
  · have ht2 : 2 ≤ t := by
      by_cases ht_eq : t = 1
      · subst ht_eq
        have hp9 : p = 9 := by omega
        subst hp9
        rcases hp.2 3 ⟨3, rfl⟩ with h | h <;> omega
      · omega
    have h2t : 4 ≤ 2 ^ t := by
      calc 4 = 2 ^ 2 := rfl
        _ ≤ 2 ^ t := Nat.pow_le_pow_right (by omega) ht2
    rw [hFp]; omega

/-- Lemma 1(4) Cap for `5 | p + 1` with `p != 19`: `rho(p) <= 32/39`. -/
theorem cap_5_ne_19 {p : Nat} (hp : IsPrime p) (hp_odd : p % 2 = 1)
    (hd : 5 ∣ p + 1) (hne : p ≠ 19) : 39 * F (p + 1) ≤ 32 * (p - 1) := by
  rcases cap_general isPrime_5 (by decide) hp hp_odd hd with hlt | ⟨t, ht1, hp1, hFp⟩
  · omega
  · have ht4 : 4 ≤ t := by
      by_cases h1 : t = 1
      · subst h1
        have hp9 : p = 9 := by omega
        subst hp9
        rcases hp.2 3 ⟨3, rfl⟩ with h | h <;> omega
      · by_cases h2 : t = 2
        · subst h2; omega
        · by_cases h3 : t = 3
          · subst h3
            have hp39 : p = 39 := by omega
            subst hp39
            rcases hp.2 3 ⟨13, rfl⟩ with h | h <;> omega
          · omega
    have h2t : 16 ≤ 2 ^ t := by
      calc 16 = 2 ^ 4 := rfl
        _ ≤ 2 ^ t := Nat.pow_le_pow_right (by omega) ht4
    rw [hFp]; omega

/-- Lemma 1(4) Cap for `7 | p + 1` with `p != 13`: `rho(p) <= 32/37`. -/
theorem cap_7_ne_13 {p : Nat} (hp : IsPrime p) (hp_odd : p % 2 = 1)
    (hd : 7 ∣ p + 1) (hne : p ≠ 13) : 37 * F (p + 1) ≤ 32 * (p - 1) := by
  rcases cap_general isPrime_7 (by decide) hp hp_odd hd with hlt | ⟨t, ht1, hp1, hFp⟩
  · omega
  · have ht5 : 5 ≤ t := by
      by_cases h1 : t = 1
      · subst h1; omega
      · by_cases h2 : t = 2
        · subst h2
          have hp27 : p = 27 := by omega
          subst hp27
          rcases hp.2 3 ⟨9, rfl⟩ with h | h <;> omega
        · by_cases h3 : t = 3
          · subst h3
            have hp55 : p = 55 := by omega
            subst hp55
            rcases hp.2 5 ⟨11, rfl⟩ with h | h <;> omega
          · by_cases h4 : t = 4
            · subst h4
              have hp111 : p = 111 := by omega
              subst hp111
              rcases hp.2 3 ⟨37, rfl⟩ with h | h <;> omega
            · omega
    have h2t : 32 ≤ 2 ^ t := by
      calc 32 = 2 ^ 5 := rfl
        _ ≤ 2 ^ t := Nat.pow_le_pow_right (by omega) ht5
    rw [hFp]; omega

/-- Lemma 1(4) Cap for `11 | p + 1`: `rho(p) <= 20/21` always. -/
theorem cap_11 {p : Nat} (hp : IsPrime p) (hp_odd : p % 2 = 1) (hd : 11 ∣ p + 1) :
    21 * F (p + 1) ≤ 20 * (p - 1) := by
  rcases cap_general isPrime_11 (by decide) hp hp_odd hd with hlt | ⟨t, ht1, hp1, hFp⟩
  · omega
  · have ht2 : 2 ≤ t := by
      by_cases h1 : t = 1
      · subst h1
        have hp21 : p = 21 := by omega
        subst hp21
        rcases hp.2 3 ⟨7, rfl⟩ with h | h <;> omega
      · omega
    have h2t : 4 ≤ 2 ^ t := by
      calc 4 = 2 ^ 2 := rfl
        _ ≤ 2 ^ t := Nat.pow_le_pow_right (by omega) ht2
    rw [hFp]; omega

/-- Lemma 1(4) Cap for `13 | p + 1`: `rho(p) <= 16/17` always. -/
theorem cap_13 {p : Nat} (hp : IsPrime p) (hp_odd : p % 2 = 1) (hd : 13 ∣ p + 1) :
    17 * F (p + 1) ≤ 16 * (p - 1) := by
  rcases cap_general isPrime_13 (by decide) hp hp_odd hd with hlt | ⟨t, ht1, hp1, hFp⟩
  · omega
  · have ht3 : 3 ≤ t := by
      by_cases h1 : t = 1
      · subst h1
        have hp25 : p = 25 := by omega
        subst hp25
        rcases hp.2 5 ⟨5, rfl⟩ with h | h <;> omega
      · by_cases h2 : t = 2
        · subst h2
          have hp51 : p = 51 := by omega
          subst hp51
          rcases hp.2 3 ⟨17, rfl⟩ with h | h <;> omega
        · omega
    have h2t : 8 ≤ 2 ^ t := by
      calc 8 = 2 ^ 3 := rfl
        _ ≤ 2 ^ t := Nat.pow_le_pow_right (by omega) ht3
    rw [hFp]; omega

theorem non_mersenne_11 : isMersenneBool 11 = false :=
  non_mersenne_of_odd_prime_dvd isPrime_3 (by decide) ⟨4, rfl⟩

theorem non_mersenne_19 : isMersenneBool 19 = false :=
  non_mersenne_of_odd_prime_dvd isPrime_5 (by decide) ⟨4, rfl⟩

theorem non_mersenne_23 : isMersenneBool 23 = false :=
  non_mersenne_of_odd_prime_dvd isPrime_3 (by decide) ⟨8, rfl⟩

theorem non_mersenne_47 : isMersenneBool 47 = false :=
  non_mersenne_of_odd_prime_dvd isPrime_3 (by decide) ⟨16, rfl⟩


/-! ## Section 4: Tight Logarithm-Free Mersenne Bound (Lemma 2) -/

theorem sub_one_dvd_pow_sub_one (x v : Nat) (hx : 1 ≤ x) : x - 1 ∣ x ^ v - 1 := by
  induction v with
  | zero => simp
  | succ k ih =>
    rcases ih with ⟨c, hc⟩
    refine ⟨x * c + 1, ?_⟩
    have hx_pow : 1 ≤ x ^ k := Nat.pow_pos hx
    have h1 : x ^ (k + 1) - 1 = x * (x ^ k - 1) + (x - 1) := by
      rw [Nat.pow_succ, Nat.mul_comm (x ^ k) x, Nat.mul_sub_left_distrib, Nat.mul_one]
      have : x ≤ x * x ^ k := by
        calc x = x * 1 := (Nat.mul_one x).symm
          _ ≤ x * x ^ k := Nat.mul_le_mul_left x hx_pow
      omega
    rw [h1, hc, Nat.mul_add, Nat.mul_one, Nat.mul_left_comm]

theorem mersenne_exp_prime {t : Nat} (hp : IsPrime (2 ^ t - 1)) : IsPrime t := by
  have ht2 : 2 ≤ t := by
    by_cases h0 : t = 0
    · subst h0; have := hp.two_le; simp at this
    · by_cases h1 : t = 1
      · subst h1; have := hp.two_le; simp at this
      · omega
  refine ⟨ht2, ?_⟩
  intro u hu
  by_cases hu1 : u = 1
  · exact Or.inl hu1
  · by_cases hut : u = t
    · exact Or.inr hut
    · exfalso
      rcases hu with ⟨v, hv⟩
      have hu2 : 2 ≤ u := by
        by_cases h0 : u = 0
        · subst h0; simp at hv; omega
        · omega
      have hv2 : 2 ≤ v := by
        by_cases h0 : v = 0
        · subst h0; simp at hv; omega
        · by_cases h1 : v = 1
          · subst h1; simp at hv; exact absurd hv.symm hut
          · omega
      have hdvd : 2 ^ u - 1 ∣ 2 ^ t - 1 := by
        rw [hv, Nat.pow_mul]
        exact sub_one_dvd_pow_sub_one (2 ^ u) v (Nat.pow_pos (by omega))
      have hgt1 : 2 ^ u - 1 ≠ 1 := by
        have : 4 ≤ 2 ^ u := by
          calc 4 = 2 ^ 2 := rfl
            _ ≤ 2 ^ u := Nat.pow_le_pow_right (by omega) hu2
        omega
      have hlt : 2 ^ u - 1 < 2 ^ t - 1 := by
        have : u < t := by
          calc u = u * 1 := (Nat.mul_one u).symm
            _ < u * v := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
            _ = t := hv.symm
        have hpow : 2 ^ u < 2 ^ t := Nat.pow_lt_pow_right (by omega) this
        have : 1 ≤ 2 ^ u := Nat.pow_pos (by omega)
        omega
      rcases hp.2 _ hdvd with h1 | h2
      · exact hgt1 h1
      · omega

theorem mersenne_classify {p : Nat} (hp : IsPrime p) (hm : isMersenneBool p = true) :
    p ∈ [3, 7, 31, 127, 8191] ∨ 17 ≤ v2 (p + 1) := by
  have hu1 : oddPart (p + 1) = 1 := of_decide_eq_true hm
  have hfac := two_pow_v2_mul_oddPart (p + 1)
  rw [hu1, Nat.mul_one] at hfac
  generalize ht_eq : v2 (p + 1) = t at hfac ⊢
  have h2t_pos : 1 ≤ 2 ^ t := Nat.pow_pos (by omega)
  have hp_eq : p = 2 ^ t - 1 := by omega
  have ht_pr : IsPrime t := mersenne_exp_prime (hp_eq ▸ hp)
  by_cases h17 : 17 ≤ t
  · exact Or.inr h17
  · left
    have hlt : t ≤ 16 := by omega
    have hcases : t = 2 ∨ t = 3 ∨ t = 5 ∨ t = 7 ∨ t = 11 ∨ t = 13 := by
      have ht2 := ht_pr.two_le
      have hnot4 : t ≠ 4 := fun h => by subst h; rcases ht_pr.2 2 ⟨2, rfl⟩ with a | a <;> omega
      have hnot6 : t ≠ 6 := fun h => by subst h; rcases ht_pr.2 2 ⟨3, rfl⟩ with a | a <;> omega
      have hnot8 : t ≠ 8 := fun h => by subst h; rcases ht_pr.2 2 ⟨4, rfl⟩ with a | a <;> omega
      have hnot9 : t ≠ 9 := fun h => by subst h; rcases ht_pr.2 3 ⟨3, rfl⟩ with a | a <;> omega
      have hnot10 : t ≠ 10 := fun h => by subst h; rcases ht_pr.2 2 ⟨5, rfl⟩ with a | a <;> omega
      have hnot12 : t ≠ 12 := fun h => by subst h; rcases ht_pr.2 2 ⟨6, rfl⟩ with a | a <;> omega
      have hnot14 : t ≠ 14 := fun h => by subst h; rcases ht_pr.2 2 ⟨7, rfl⟩ with a | a <;> omega
      have hnot15 : t ≠ 15 := fun h => by subst h; rcases ht_pr.2 3 ⟨5, rfl⟩ with a | a <;> omega
      have hnot16 : t ≠ 16 := fun h => by subst h; rcases ht_pr.2 2 ⟨8, rfl⟩ with a | a <;> omega
      omega
    rcases hcases with h | h | h | h | h | h
    · subst h; rw [hp_eq]; decide
    · subst h; rw [hp_eq]; decide
    · subst h; rw [hp_eq]; decide
    · subst h; rw [hp_eq]; decide
    · exfalso
      rw [h] at hp_eq
      have hp2047 : p = 2047 := hp_eq
      subst hp2047
      rcases hp.2 23 ⟨89, by decide⟩ with a | a <;> omega
    · subst h; rw [hp_eq]; decide

/-- Pure-Nat geometric sum bound: sum of distinct powers of 2 up to `K` is `<= 2^(K+1) - 1`. -/
theorem sum_distinct_pow_two_le (K : Nat) :
    ∀ A : List Nat, A.Nodup → (∀ i ∈ A, i ≤ K) →
      (A.map (fun i => 2 ^ i)).sum ≤ 2 ^ (K + 1) - 1 := by
  induction K with
  | zero =>
    intro A hnd hle
    cases A with
    | nil => simp
    | cons a t =>
      have ha0 : a = 0 := by have := hle a (by simp); omega
      subst ha0
      cases t with
      | nil => simp
      | cons b t' =>
        have hb0 : b = 0 := by have := hle b (by simp); omega
        subst hb0
        have := (List.nodup_cons.mp hnd).1
        simp at this
  | succ k ih =>
    intro A hnd hle
    by_cases hmem : k + 1 ∈ A
    · have hperm : List.Perm A ((k + 1) :: A.erase (k + 1)) := List.perm_cons_erase hmem
      have hnd' : ((k + 1) :: A.erase (k + 1)).Nodup := (List.Perm.nodup_iff hperm).mp hnd
      have hnot_e : k + 1 ∉ A.erase (k + 1) := (List.nodup_cons.mp hnd').1
      have he_nd : (A.erase (k + 1)).Nodup := (List.nodup_cons.mp hnd').2
      have he_le : ∀ i ∈ A.erase (k + 1), i ≤ k := by
        intro i hi
        have hiA : i ∈ A := hperm.symm.subset (by simp [hi])
        have hne : i ≠ k + 1 := fun h => hnot_e (h ▸ hi)
        have := hle i hiA
        omega
      have hih := ih (A.erase (k + 1)) he_nd he_le
      rw [perm_sum_eq (hperm.map _), List.map_cons, List.sum_cons]
      have hpow : 2 ^ (k + 2) = 2 ^ (k + 1) + 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
      have hge1 : 1 ≤ 2 ^ (k + 1) := Nat.pow_pos (by omega)
      omega
    · have hle' : ∀ i ∈ A, i ≤ k := by
        intro i hi
        have hne : i ≠ k + 1 := fun h => hmem (h ▸ hi)
        have := hle i hi
        omega
      have hih := ih A hnd hle'
      have hle_pow : 2 ^ (k + 1) ≤ 2 ^ (k + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      omega

/-- Pure-Nat Weierstrass product inequality. -/
theorem weierstrass_nat (M : Nat) (J : List Nat) (hle : ∀ j ∈ J, 1 ≤ j ∧ j ≤ M) :
    (2 ^ M - (J.map (fun j => 2 ^ (M - j))).sum) * (J.map (fun j => 2 ^ j)).prod ≤
    2 ^ M * (J.map (fun j => 2 ^ j - 1)).prod := by
  induction J with
  | nil => simp
  | cons j t ih =>
    simp only [List.map_cons, List.sum_cons, List.prod_cons]
    have hj1 : 1 ≤ j := (hle j (by simp)).1
    have hjM : j ≤ M := (hle j (by simp)).2
    have hrec := ih (fun x hx => hle x (by simp [hx]))
    generalize hS_def : (t.map (fun x => 2 ^ (M - x))).sum = S at hrec ⊢
    generalize hP_def : (t.map (fun x => 2 ^ x)).prod = P at hrec ⊢
    generalize hQ_def : (t.map (fun x => 2 ^ x - 1)).prod = Q at hrec ⊢
    have h2j_pos : 2 ≤ 2 ^ j := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) hj1
    have hpow_split : 2 ^ (M - j) * 2 ^ j = 2 ^ M := by
      rw [← Nat.pow_add, Nat.sub_add_cancel hjM]
    -- Compare `(2^M - (2^(M-j) + S)) * 2^j <= (2^j - 1) * (2^M - S)`.
    have hcoef : (2 ^ M - (2 ^ (M - j) + S)) * 2 ^ j ≤ (2 ^ j - 1) * (2 ^ M - S) := by
      by_cases hbig : 2 ^ (M - j) + S ≥ 2 ^ M
      · have : 2 ^ M - (2 ^ (M - j) + S) = 0 := Nat.sub_eq_zero_of_le hbig
        rw [this, Nat.zero_mul]; exact Nat.zero_le _
      · have hlt : 2 ^ (M - j) + S < 2 ^ M := by omega
        have hS_lt : S ≤ 2 ^ M := Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left S _) hlt)
        have hL : (2 ^ M - (2 ^ (M - j) + S)) * 2 ^ j + (2 ^ M + S * 2 ^ j) = 2 ^ M * 2 ^ j := by
          rw [Nat.sub_mul, Nat.add_mul, hpow_split]
          have hle1 : 2 ^ M + S * 2 ^ j ≤ 2 ^ M * 2 ^ j := by
            rw [← hpow_split, ← Nat.add_mul]
            exact Nat.mul_le_mul_right _ (by omega)
          omega
        have hR : (2 ^ j - 1) * (2 ^ M - S) + (2 ^ M + S * 2 ^ j) = 2 ^ M * 2 ^ j + S := by
          rw [Nat.sub_mul, Nat.one_mul, Nat.mul_sub_left_distrib]
          have h1 : 2 ^ j * S ≤ 2 ^ j * 2 ^ M := Nat.mul_le_mul_left _ hS_lt
          have h2 : 2 ^ M - S ≤ 2 ^ j * 2 ^ M - 2 ^ j * S := by
            rw [← Nat.mul_sub_left_distrib]
            calc 2 ^ M - S = 1 * (2 ^ M - S) := (Nat.one_mul _).symm
              _ ≤ 2 ^ j * (2 ^ M - S) := Nat.mul_le_mul_right _ (by omega)
          have hc1 : 2 ^ j * 2 ^ M = 2 ^ M * 2 ^ j := Nat.mul_comm _ _
          have hc2 : 2 ^ j * S = S * 2 ^ j := Nat.mul_comm _ _
          omega
        omega
    calc (2 ^ M - (2 ^ (M - j) + S)) * (2 ^ j * P)
        = ((2 ^ M - (2 ^ (M - j) + S)) * 2 ^ j) * P := (Nat.mul_assoc _ _ _).symm
      _ ≤ ((2 ^ j - 1) * (2 ^ M - S)) * P := Nat.mul_le_mul_right P hcoef
      _ = (2 ^ j - 1) * ((2 ^ M - S) * P) := Nat.mul_assoc _ _ _
      _ ≤ (2 ^ j - 1) * (2 ^ M * Q) := Nat.mul_le_mul_left _ hrec
      _ = 2 ^ M * ((2 ^ j - 1) * Q) := Nat.mul_left_comm _ _ _

/-- Tail Mersenne bound: for any duplicate-free list `J` of integers `>= 16`,
    `32767 * prod(2^j) < 32768 * prod(2^j - 1)`. -/
theorem tail_weierstrass_bound (J : List Nat) (hnd : J.Nodup) (h16 : ∀ j ∈ J, 16 ≤ j) :
    32767 * (J.map (fun j => 2 ^ j)).prod < 32768 * (J.map (fun j => 2 ^ j - 1)).prod := by
  let M := J.foldr max 16
  have hM16 : 16 ≤ M := le_foldr_max_init 16 J
  have hleM : ∀ j ∈ J, j ≤ M := fun _ hj => mem_le_foldr_max 16 hj
  let A := J.map (fun j => M - j)
  have hA_nd : A.Nodup := by
    apply nodup_map_on _ hnd
    intro x hx y hy hxy
    have hxM := hleM x hx
    have hyM := hleM y hy
    omega
  have hA_le : ∀ i ∈ A, i ≤ M - 16 := by
    intro i hi
    rcases List.mem_map.mp hi with ⟨j, hj, rfl⟩
    have := h16 j hj
    omega
  have hsum_A : (A.map (fun i => 2 ^ i)).sum ≤ 2 ^ (M - 16 + 1) - 1 :=
    sum_distinct_pow_two_le (M - 16) A hA_nd hA_le
  have hsum_eq : (J.map (fun j => 2 ^ (M - j))).sum = (A.map (fun i => 2 ^ i)).sum := by
    simp [A, List.map_map, Function.comp_def]
  have hK : M - 16 + 1 = M - 15 := by omega
  rw [hK] at hsum_A
  rw [← hsum_eq] at hsum_A
  have h2M : 2 ^ M = 2 ^ (M - 15) * 32768 := by
    have hsplit : M = (M - 15) + 15 := by omega
    calc 2 ^ M = 2 ^ ((M - 15) + 15) := by rw [← hsplit]
      _ = 2 ^ (M - 15) * 2 ^ 15 := Nat.pow_add 2 (M - 15) 15
      _ = 2 ^ (M - 15) * 32768 := rfl
  have hcoeff_lt : 2 ^ (M - 15) * 32767 < 2 ^ M - (J.map (fun j => 2 ^ (M - j))).sum := by
    have hpos : 1 ≤ 2 ^ (M - 15) := Nat.pow_pos (by omega)
    omega
  have hP_pos : 0 < (J.map (fun j => 2 ^ j)).prod :=
    list_prod_pos (fun x hx => by
      rcases List.mem_map.mp hx with ⟨j, _, rfl⟩
      exact Nat.pow_pos (by omega))
  have hw := weierstrass_nat M J (fun j hj => ⟨by have := h16 j hj; omega, hleM j hj⟩)
  have hmul_lt : 2 ^ (M - 15) * (32767 * (J.map (fun j => 2 ^ j)).prod) <
      2 ^ (M - 15) * (32768 * (J.map (fun j => 2 ^ j - 1)).prod) := by
    calc 2 ^ (M - 15) * (32767 * (J.map (fun j => 2 ^ j)).prod)
        = (2 ^ (M - 15) * 32767) * (J.map (fun j => 2 ^ j)).prod := (Nat.mul_assoc _ _ _).symm
      _ < (2 ^ M - (J.map (fun j => 2 ^ (M - j))).sum) * (J.map (fun j => 2 ^ j)).prod :=
          Nat.mul_lt_mul_of_pos_right hcoeff_lt hP_pos
      _ ≤ 2 ^ M * (J.map (fun j => 2 ^ j - 1)).prod := hw
      _ = 2 ^ (M - 15) * (32768 * (J.map (fun j => 2 ^ j - 1)).prod) := by
          rw [h2M, Nat.mul_assoc]
  exact Nat.lt_of_mul_lt_mul_left hmul_lt

/-- Convert `M_big` (Mersenne primes with `v2(p+1) >= 17`) to the tail Weierstrass bound. -/
theorem mersenne_big_bound (Mbig : List Nat) (hnd : Mbig.Nodup)
    (hm : ∀ p ∈ Mbig, IsPrime p ∧ isMersenneBool p = true ∧ 17 ≤ v2 (p + 1)) :
    32767 * (Mbig.map (fun p => F (p + 1))).prod <
    32768 * (Mbig.map (fun p => p - 1)).prod := by
  let J := Mbig.map (fun p => v2 (p + 1) - 1)
  have hJ_nd : J.Nodup := by
    apply nodup_map_on _ hnd
    intro p hp q hq heq
    have hmp := (hm p hp).2.1
    have hmq := (hm q hq).2.1
    have htp := (hm p hp).2.2
    have htq := (hm q hq).2.2
    have hup : oddPart (p + 1) = 1 := of_decide_eq_true hmp
    have huq : oddPart (q + 1) = 1 := of_decide_eq_true hmq
    have hfp := two_pow_v2_mul_oddPart (p + 1)
    have hfq := two_pow_v2_mul_oddPart (q + 1)
    rw [hup, Nat.mul_one] at hfp
    rw [huq, Nat.mul_one] at hfq
    have hveq : v2 (p + 1) = v2 (q + 1) := by omega
    rw [hveq] at hfp
    omega
  have hJ16 : ∀ j ∈ J, 16 ≤ j := by
    intro j hj
    rcases List.mem_map.mp hj with ⟨p, hp, rfl⟩
    have := (hm p hp).2.2; omega
  have htw := tail_weierstrass_bound J hJ_nd hJ16
  have hnum_gen : ∀ L : List Nat,
      (∀ p ∈ L, IsPrime p ∧ isMersenneBool p = true ∧ 17 ≤ v2 (p + 1)) →
      (L.map (fun p => F (p + 1))).prod =
        2 ^ L.length * ((L.map (fun p => v2 (p + 1) - 1)).map (fun j => 2 ^ j)).prod := by
    intro L hL
    induction L with
    | nil => simp
    | cons p t ih =>
      simp only [List.map_cons, List.prod_cons, List.length_cons]
      have hmp := (hL p (by simp)).2.1
      have htp := (hL p (by simp)).2.2
      have hup : oddPart (p + 1) = 1 := of_decide_eq_true hmp
      have hfp := two_pow_v2_mul_oddPart (p + 1)
      rw [hup, Nat.mul_one] at hfp
      have hFp : F (p + 1) = 2 * 2 ^ (v2 (p + 1) - 1) := by
        generalize ht_v : v2 (p + 1) = tv at hfp htp ⊢
        have hsplit : tv = (tv - 1) + 1 := by omega
        calc F (p + 1) = F (2 ^ tv) := by rw [← hfp]
          _ = 2 ^ tv := F_pow_two _
          _ = 2 ^ ((tv - 1) + 1) := by rw [← hsplit]
          _ = 2 * 2 ^ (tv - 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      have hih := ih (fun x hx => hL x (by simp [hx]))
      rw [hFp, hih, Nat.pow_succ, Nat.mul_comm (2 ^ t.length) 2]
      simp only [Nat.mul_assoc, Nat.mul_left_comm]
  have hden_gen : ∀ L : List Nat,
      (∀ p ∈ L, IsPrime p ∧ isMersenneBool p = true ∧ 17 ≤ v2 (p + 1)) →
      (L.map (fun p => p - 1)).prod =
        2 ^ L.length * ((L.map (fun p => v2 (p + 1) - 1)).map (fun j => 2 ^ j - 1)).prod := by
    intro L hL
    induction L with
    | nil => simp
    | cons p t ih =>
      simp only [List.map_cons, List.prod_cons, List.length_cons]
      have hmp := (hL p (by simp)).2.1
      have htp := (hL p (by simp)).2.2
      have hup : oddPart (p + 1) = 1 := of_decide_eq_true hmp
      have hfp := two_pow_v2_mul_oddPart (p + 1)
      rw [hup, Nat.mul_one] at hfp
      have hp1 : p - 1 = 2 * (2 ^ (v2 (p + 1) - 1) - 1) := by
        have hsplit : 2 ^ v2 (p + 1) = 2 * 2 ^ (v2 (p + 1) - 1) := by
          have he : v2 (p + 1) = (v2 (p + 1) - 1) + 1 := by omega
          calc 2 ^ v2 (p + 1) = 2 ^ ((v2 (p + 1) - 1) + 1) := by rw [← he]
            _ = 2 * 2 ^ (v2 (p + 1) - 1) := by rw [Nat.pow_succ, Nat.mul_comm]
        have hge : 1 ≤ 2 ^ (v2 (p + 1) - 1) := Nat.pow_pos (by omega)
        omega
      have hih := ih (fun x hx => hL x (by simp [hx]))
      rw [hp1, hih, Nat.pow_succ, Nat.mul_comm (2 ^ t.length) 2]
      simp only [Nat.mul_assoc, Nat.mul_left_comm]
  have hnum := hnum_gen Mbig hm
  have hden := hden_gen Mbig hm
  rw [hnum, hden]
  calc 32767 * (2 ^ Mbig.length * (J.map (fun j => 2 ^ j)).prod)
      = 2 ^ Mbig.length * (32767 * (J.map (fun j => 2 ^ j)).prod) := Nat.mul_left_comm _ _ _
    _ < 2 ^ Mbig.length * (32768 * (J.map (fun j => 2 ^ j - 1)).prod) :=
        Nat.mul_lt_mul_of_pos_left htw (Nat.pow_pos (by omega))
    _ = 32768 * (2 ^ Mbig.length * (J.map (fun j => 2 ^ j - 1)).prod) := Nat.mul_left_comm _ _ _

/-- Product monotonicity on a sublist of primes with `p - 1 <= F(p + 1)`. -/
theorem sublist_ratio_le {A B : List Nat} (hndA : A.Nodup) (hsub : ∀ x ∈ A, x ∈ B)
    (hge : ∀ x ∈ B, x - 1 ≤ F (x + 1)) :
    (A.map (fun p => F (p + 1))).prod * (B.map (fun p => p - 1)).prod ≤
    (B.map (fun p => F (p + 1))).prod * (A.map (fun p => p - 1)).prod := by
  induction A generalizing B with
  | nil =>
    simp only [List.map_nil, List.prod_nil, Nat.one_mul, Nat.mul_one]
    clear hndA hsub
    induction B with
    | nil => simp
    | cons b t ih =>
      simp only [List.map_cons, List.prod_cons]
      exact Nat.mul_le_mul (hge b (by simp)) (ih (fun x hx => hge x (by simp [hx])))
  | cons a t ih =>
    have ha_not_t : a ∉ t := (List.nodup_cons.mp hndA).1
    have ht_nd : t.Nodup := (List.nodup_cons.mp hndA).2
    have haB : a ∈ B := hsub a (by simp)
    have hperm : List.Perm B (a :: B.erase a) := List.perm_cons_erase haB
    have hsub' : ∀ x ∈ t, x ∈ B.erase a := by
      intro x hx
      have hne : x ≠ a := fun h => ha_not_t (h ▸ hx)
      have hmem : x ∈ a :: B.erase a := hperm.subset (hsub x (by simp [hx]))
      cases List.mem_cons.mp hmem with
      | inl h => exact absurd h hne
      | inr h => exact h
    have hge' : ∀ x ∈ B.erase a, x - 1 ≤ F (x + 1) := fun x hx =>
      hge x (hperm.symm.subset (by simp [hx]))
    have hih := ih ht_nd hsub' hge'
    rw [perm_prod_eq (hperm.map (fun p => p - 1)), perm_prod_eq (hperm.map (fun p => F (p + 1)))]
    simp only [List.map_cons, List.prod_cons]
    calc (F (a + 1) * (t.map (fun p => F (p + 1))).prod) * ((a - 1) * ((B.erase a).map (fun p => p - 1)).prod)
        = (F (a + 1) * (a - 1)) * ((t.map (fun p => F (p + 1))).prod * ((B.erase a).map (fun p => p - 1)).prod) := by
          simp only [Nat.mul_assoc, Nat.mul_left_comm]
      _ ≤ (F (a + 1) * (a - 1)) * (((B.erase a).map (fun p => F (p + 1))).prod * (t.map (fun p => p - 1)).prod) :=
          Nat.mul_le_mul_left _ hih
      _ = (F (a + 1) * ((B.erase a).map (fun p => F (p + 1))).prod) * ((a - 1) * (t.map (fun p => p - 1)).prod) := by
          simp only [Nat.mul_assoc, Nat.mul_left_comm]

theorem F_small_mersenne_values :
    F 4 = 4 ∧ F 8 = 8 ∧ F 32 = 32 ∧ F 128 = 128 ∧ F 8192 = 8192 := by
  have h4 : F 4 = 4 := by simpa using F_pow_two 2
  have h8 : F 8 = 8 := by simpa using F_pow_two 3
  have h32 : F 32 = 32 := by simpa using F_pow_two 5
  have h128 : F 128 = 128 := by simpa using F_pow_two 7
  have h8192 : F 8192 = 8192 := by simpa using F_pow_two 13
  exact ⟨h4, h8, h32, h128, h8192⟩

/-- Unified Mersenne bound parameterized by allowed small Mersenne set `Small`. -/
theorem mersenne_bound_general (M Small : List Nat) (hnd : M.Nodup)
    (hm : ∀ p ∈ M, IsPrime p ∧ isMersenneBool p = true)
    (hsmall_cover : ∀ p ∈ M, p ∈ [3, 7, 31, 127, 8191] → p ∈ Small)
    (hsmall_sub : ∀ p ∈ Small, p ∈ [3, 7, 31, 127, 8191]) :
    32767 * (Small.map (fun p => p - 1)).prod * (M.map (fun p => F (p + 1))).prod <
    32768 * (Small.map (fun p => F (p + 1))).prod * (M.map (fun p => p - 1)).prod := by
  let Ms := M.filter (fun p => decide (p ∈ [3, 7, 31, 127, 8191]))
  let Mb := M.filter (fun p => !decide (p ∈ [3, 7, 31, 127, 8191]))
  have hperm : List.Perm M (Ms ++ Mb) := by
    have hnd_s : Ms.Nodup := nodup_filter _ hnd
    have hnd_b : Mb.Nodup := nodup_filter _ hnd
    have hdisj : ∀ a ∈ Ms, a ∉ Mb := by
      intro a ha hb
      simp only [Ms, Mb, List.mem_filter, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not] at ha hb
      exact hb.2 ha.2
    apply perm_of_nodup_iff hnd (List.nodup_append.mpr ⟨hnd_s, hnd_b, fun a ha b hb h => by subst h; exact hdisj a ha hb⟩)
    intro x
    simp only [Ms, Mb, List.mem_append, List.mem_filter, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]
    constructor
    · intro hx
      by_cases h : x ∈ [3, 7, 31, 127, 8191]
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr ⟨hx, h⟩
    · intro h; rcases h with ⟨hx, _⟩ | ⟨hx, _⟩ <;> exact hx
  have hMs_sub : ∀ p ∈ Ms, p ∈ Small := by
    intro p hp
    simp only [Ms, List.mem_filter, decide_eq_true_eq] at hp
    exact hsmall_cover p hp.1 hp.2
  have hSmall_ge : ∀ p ∈ Small, p - 1 ≤ F (p + 1) := by
    intro p hp
    have hmem := hsmall_sub p hp
    have ⟨h4, h8, h32, h128, h8192⟩ := F_small_mersenne_values
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl
    · rw [show (3 + 1 : Nat) = 4 from rfl, h4]; omega
    · rw [show (7 + 1 : Nat) = 8 from rfl, h8]; omega
    · rw [show (31 + 1 : Nat) = 32 from rfl, h32]; omega
    · rw [show (127 + 1 : Nat) = 128 from rfl, h128]; omega
    · rw [show (8191 + 1 : Nat) = 8192 from rfl, h8192]; omega
  have hMs_le := sublist_ratio_le (nodup_filter _ hnd) hMs_sub hSmall_ge
  have hMb_cond : ∀ p ∈ Mb, IsPrime p ∧ isMersenneBool p = true ∧ 17 ≤ v2 (p + 1) := by
    intro p hp
    simp only [Mb, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not] at hp
    have ⟨hpr, hmer⟩ := hm p hp.1
    rcases mersenne_classify hpr hmer with hin | h17
    · exact absurd hin hp.2
    · exact ⟨hpr, hmer, h17⟩
  have hMb_lt := mersenne_big_bound Mb (nodup_filter _ hnd) hMb_cond
  have hMs_den_pos : 0 < (Ms.map (fun p => p - 1)).prod :=
    list_prod_pos (fun x hx => by
      rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
      simp only [Ms, List.mem_filter] at hp
      have := (hm p hp.1).1.two_le; omega)
  have hMb_num_pos : 0 < (Mb.map (fun p => F (p + 1))).prod :=
    list_prod_pos (fun x hx => by
      rcases List.mem_map.mp hx with ⟨p, _, rfl⟩
      exact F_pos (by omega))
  have hSmall_num_pos : 0 < (Small.map (fun p => F (p + 1))).prod :=
    list_prod_pos (fun x hx => by
      rcases List.mem_map.mp hx with ⟨p, _, rfl⟩
      exact F_pos (by omega))
  have hM_num : (M.map (fun p => F (p + 1))).prod =
      (Ms.map (fun p => F (p + 1))).prod * (Mb.map (fun p => F (p + 1))).prod := by
    rw [perm_prod_eq (hperm.map _), List.map_append, List.prod_append]
  have hM_den : (M.map (fun p => p - 1)).prod =
      (Ms.map (fun p => p - 1)).prod * (Mb.map (fun p => p - 1)).prod := by
    rw [perm_prod_eq (hperm.map _), List.map_append, List.prod_append]
  rw [hM_num, hM_den]
  let SN := (Small.map (fun p => F (p + 1))).prod
  let SD := (Small.map (fun p => p - 1)).prod
  let MsN := (Ms.map (fun p => F (p + 1))).prod
  let MsD := (Ms.map (fun p => p - 1)).prod
  let MbN := (Mb.map (fun p => F (p + 1))).prod
  let MbD := (Mb.map (fun p => p - 1)).prod
  calc 32767 * SD * (MsN * MbN)
      = (MsN * SD) * (32767 * MbN) := by simp only [Nat.mul_assoc, Nat.mul_left_comm]
    _ ≤ (SN * MsD) * (32767 * MbN) := Nat.mul_le_mul_right _ hMs_le
    _ < (SN * MsD) * (32768 * MbD) := Nat.mul_lt_mul_of_pos_left hMb_lt (Nat.mul_pos hSmall_num_pos hMs_den_pos)
    _ = 32768 * SN * (MsD * MbD) := by simp only [Nat.mul_assoc, Nat.mul_left_comm]

/-- Lemma 2 (Full): `625 * (2 * prod_{p in M} F(p+1)) < 3613 * prod_{p in M} (p-1)`,
    corresponding to `2 * prod_{p in M} rho(p) < 3613/625 = 5.7808`. -/
theorem mersenne_bound_full (M : List Nat) (hnd : M.Nodup)
    (hm : ∀ p ∈ M, IsPrime p ∧ isMersenneBool p = true) :
    625 * (2 * (M.map (fun p => F (p + 1))).prod) < 3613 * (M.map (fun p => p - 1)).prod := by
  have hgen := mersenne_bound_general M [3, 7, 31, 127, 8191] hnd hm
    (fun _ _ h => h) (fun _ h => h)
  have ⟨h4, h8, h32, h128, h8192⟩ := F_small_mersenne_values
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
             h4, h8, h32, h128, h8192] at hgen
  omega

/-- Lemma 2 (Missing `3`): `1250 * (2 * prod_{p in M} F(p+1)) < 3613 * prod_{p in M} (p-1)`. -/
theorem mersenne_bound_no3 (M : List Nat) (hnd : M.Nodup)
    (hm : ∀ p ∈ M, IsPrime p ∧ isMersenneBool p = true) (hno3 : 3 ∉ M) :
    1250 * (2 * (M.map (fun p => F (p + 1))).prod) < 3613 * (M.map (fun p => p - 1)).prod := by
  have hgen := mersenne_bound_general M [7, 31, 127, 8191] hnd hm
    (fun p hp hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem ⊢
      rcases hmem with rfl | h
      · exact absurd hp hno3
      · exact h)
    (fun p hp => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp ⊢; exact Or.inr hp)
  have ⟨_, h8, h32, h128, h8192⟩ := F_small_mersenne_values
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
             h8, h32, h128, h8192] at hgen
  omega

/-- Lemma 2 (Missing `7`): `2500 * (2 * prod_{p in M} F(p+1)) < 3613 * 3 * prod_{p in M} (p-1)`. -/
theorem mersenne_bound_no7 (M : List Nat) (hnd : M.Nodup)
    (hm : ∀ p ∈ M, IsPrime p ∧ isMersenneBool p = true) (hno7 : 7 ∉ M) :
    2500 * (2 * (M.map (fun p => F (p + 1))).prod) < 3613 * 3 * (M.map (fun p => p - 1)).prod := by
  have hgen := mersenne_bound_general M [3, 31, 127, 8191] hnd hm
    (fun p hp hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem ⊢
      rcases hmem with rfl | rfl | h
      · exact Or.inl rfl
      · exact absurd hp hno7
      · exact Or.inr h)
    (fun p hp => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp ⊢
      rcases hp with rfl | h
      · exact Or.inl rfl
      · exact Or.inr (Or.inr h))
  have ⟨h4, _, h32, h128, h8192⟩ := F_small_mersenne_values
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
             h4, h32, h128, h8192] at hgen
  omega



/-! ## Section 5: Even-Order Lockouts for `2^a + 1` -/

theorem two_pow_even_mod11 (m : Nat) :
    2 ^ (2 * m) % 11 = 1 ∨ 2 ^ (2 * m) % 11 = 4 ∨
    2 ^ (2 * m) % 11 = 5 ∨ 2 ^ (2 * m) % 11 = 9 ∨
    2 ^ (2 * m) % 11 = 3 := by
  induction m with
  | zero => left; decide
  | succ k ih =>
    have : 2 ^ (2 * (k + 1)) = 4 * 2 ^ (2 * k) := by
      have h : 2 * (k + 1) = 2 + 2 * k := by omega
      rw [h, Nat.pow_add]
    rw [this]
    rcases ih with h | h | h | h | h <;> omega

theorem two_pow_even_mod3 (m : Nat) : 2 ^ (2 * m) % 3 = 1 := by
  induction m with
  | zero => decide
  | succ k ih =>
    have : 2 ^ (2 * (k + 1)) = 4 * 2 ^ (2 * k) := by
      have h : 2 * (k + 1) = 2 + 2 * k := by omega
      rw [h, Nat.pow_add]
    rw [this]; omega

theorem two_pow_mul4_mod5 (m : Nat) : 2 ^ (4 * m) % 5 = 1 := by
  induction m with
  | zero => decide
  | succ k ih =>
    have : 2 ^ (4 * (k + 1)) = 16 * 2 ^ (4 * k) := by
      have h : 4 * (k + 1) = 4 + 4 * k := by omega
      rw [h, Nat.pow_add]
    rw [this]; omega

theorem lockout_unitary_3 {a : Nat} (ha : a % 2 = 0) : ¬ 3 ∣ 2 ^ a + 1 := by
  intro hd
  have hmod := two_pow_even_mod3 (a / 2)
  have hpow : 2 * (a / 2) = a := by omega
  rw [hpow] at hmod
  omega

theorem lockout_unitary_5 {a : Nat} (ha : a % 4 = 0) : ¬ 5 ∣ 2 ^ a + 1 := by
  intro hd
  have hmod := two_pow_mul4_mod5 (a / 4)
  have hpow : 4 * (a / 4) = a := by omega
  rw [hpow] at hmod
  omega

theorem lockout_unitary_11 {a : Nat} (ha : a % 2 = 0) : ¬ 11 ∣ 2 ^ a + 1 := by
  intro hd
  have hmod := two_pow_even_mod11 (a / 2)
  have hpow : 2 * (a / 2) = a := by omega
  rw [hpow] at hmod
  rcases hmod with h | h | h | h | h <;> omega

theorem dvd_mul_cancel_prime_left {p a b : Nat} (hp : IsPrime p) (hnd : ¬ p ∣ a) (hd : p ∣ a * b) :
    p ∣ b :=
  (hp.dvd_mul hd).resolve_left hnd

theorem two_pow_even_extract (a : Nat) (ha : 1 ≤ a) : 2 ∣ 2 ^ a := by
  refine ⟨2 ^ (a - 1), ?_⟩
  have h : a = (a - 1) + 1 := by omega
  calc 2 ^ a = 2 ^ ((a - 1) + 1) := by rw [← h]
    _ = 2 ^ (a - 1) * 2 := Nat.pow_succ 2 (a - 1)
    _ = 2 * 2 ^ (a - 1) := Nat.mul_comm _ _

theorem three_dvd_two_pow_odd_add_one {a : Nat} (ha : a % 2 = 1) : 3 ∣ 2 ^ a + 1 := by
  have hm := two_pow_even_mod3 (a / 2)
  have hpow : 2 ^ a = 2 * 2 ^ (2 * (a / 2)) := by
    have h : a = 2 * (a / 2) + 1 := by omega
    calc 2 ^ a = 2 ^ (2 * (a / 2) + 1) := by rw [← h]
      _ = 2 ^ (2 * (a / 2)) * 2 := Nat.pow_succ 2 _
      _ = 2 * 2 ^ (2 * (a / 2)) := Nat.mul_comm _ _
  rw [hpow]; omega

theorem five_dvd_two_pow_two_mod4_add_one {a : Nat} (ha : a % 4 = 2) : 5 ∣ 2 ^ a + 1 := by
  have hm := two_pow_mul4_mod5 (a / 4)
  have hpow : 2 ^ a = 4 * 2 ^ (4 * (a / 4)) := by
    have h : a = 4 * (a / 4) + 2 := by omega
    calc 2 ^ a = 2 ^ (4 * (a / 4) + 2) := by rw [← h]
      _ = 2 ^ (4 * (a / 4)) * 2 ^ 2 := Nat.pow_add 2 _ 2
      _ = 4 * 2 ^ (4 * (a / 4)) := Nat.mul_comm _ 4
  rw [hpow]; omega

/-- Sharp odd-prime drop for any odd `x` divisible by an odd prime `q` with `x > q`:
    `q * F(x) <= (q - 1) * (x - q)`. -/
theorem F_odd_dvd_drop_sharp {q x : Nat} (hq : IsPrime q) (hq_odd : q % 2 = 1)
    (hd : q ∣ x) (hx_gt : q < x) (hx_odd : x % 2 = 1) :
    q * F x ≤ (q - 1) * (x - q) := by
  rcases hd with ⟨y, hy⟩
  have hy_pos : 1 ≤ y := by
    by_cases h0 : y = 0
    · subst h0; rw [Nat.mul_zero] at hy; omega
    · omega
  have hy_odd : y % 2 = 1 := by
    by_cases h2 : y % 2 = 0
    · have : x % 2 = 0 := by rw [hy, Nat.mul_mod, h2]; omega
      omega
    · omega
  have hy3 : 3 ≤ y := by
    by_cases h1 : y = 1
    · subst h1; simp at hy; omega
    · omega
  have hFy : F y ≤ y - 1 := F_odd_le_sub_one hy3 hy_odd
  have hFx : F x = (q - 1) * F y := by
    rw [hy, F_mul hq.pos hy_pos, F_odd_prime hq hq_odd]
  rw [hFx]
  have hxq : x - q = q * (y - 1) := by
    rw [hy, Nat.mul_sub, Nat.mul_one]
  rw [hxq]
  calc q * ((q - 1) * F y)
      = (q - 1) * (q * F y) := by simp only [Nat.mul_left_comm]
    _ ≤ (q - 1) * (q * (y - 1)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hFy)

/-! ## Section 6: Unitary Master Inequality and Elimination of `k >= 3` -/

theorem unitary_master_ineq_subset {a k : Nat} {P S : List Nat}
    (_ha : 1 ≤ a) (hk : 1 ≤ k) (hndP : P.Nodup) (hP : ∀ p ∈ P, IsPrime p ∧ p % 2 = 1)
    (heq : (2 ^ a + 1) * (P.map (· + 1)).prod = k * 2 ^ a * P.prod)
    (hndS : S.Nodup) (hSP : ∀ p ∈ S, p ∈ P ∧ isMersenneBool p = false) :
    1250 * F k * 2 ^ a * (S.map (fun p => p - 1)).prod <
    3613 * F (2 ^ a + 1) * (S.map (fun p => F (p + 1))).prod := by
  have h2a_add_pos : 1 ≤ 2 ^ a + 1 := Nat.succ_le_succ (Nat.zero_le _)
  have hP_pos : 1 ≤ P.prod := list_prod_pos (fun p hp => (hP p hp).1.pos)
  have hP1_pos : 1 ≤ (P.map (· + 1)).prod := list_prod_pos (fun x hx => by
    rcases List.mem_map.mp hx with ⟨p, _, rfl⟩; omega)
  have hF_id : F (2 ^ a + 1) * (P.map (fun p => F (p + 1))).prod =
      F k * 2 ^ a * (P.map (fun p => p - 1)).prod := by
    have hL : F ((2 ^ a + 1) * (P.map (· + 1)).prod) =
        F (2 ^ a + 1) * (P.map (fun p => F (p + 1))).prod := by
      rw [F_mul h2a_add_pos hP1_pos, F_list_prod (fun x hx => by
        rcases List.mem_map.mp hx with ⟨p, _, rfl⟩; omega), List.map_map]; rfl
    have hR : F (k * 2 ^ a * P.prod) = F k * 2 ^ a * (P.map (fun p => p - 1)).prod := by
      rw [F_mul (Nat.mul_pos hk (Nat.pow_pos (by omega))) hP_pos,
          F_mul hk (Nat.pow_pos (by omega)), F_pow_two,
          F_list_prod (fun p hp => (hP p hp).1.pos)]
      congr 1
      rw [List.map_congr_left (fun p hp => F_odd_prime (hP p hp).1 (hP p hp).2)]
    rw [← hL, heq, hR]
  let M := P.filter isMersenneBool
  let R := P.filter (fun p => !isMersenneBool p && !decide (p ∈ S))
  have hpermP : List.Perm P (M ++ S ++ R) := by
    have hndM : M.Nodup := nodup_filter _ hndP
    have hndR : R.Nodup := nodup_filter _ hndP
    have hMS : ∀ x ∈ M, ∀ y ∈ S, x ≠ y := by
      intro x hxM y hyS hxy; subst hxy
      simp only [M, List.mem_filter] at hxM
      have := (hSP x hyS).2; rw [hxM.2] at this; cases this
    have hMR : ∀ x ∈ M, ∀ y ∈ R, x ≠ y := by
      intro x hxM y hyR hxy; subst hxy
      simp only [M, R, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at hxM hyR
      rw [hxM.2] at hyR; cases hyR.2.1
    have hSR : ∀ x ∈ S, ∀ y ∈ R, x ≠ y := by
      intro x hxS y hyR hxy; subst hxy
      simp only [R, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hyR
      exact hyR.2.2 hxS
    have hndMSR : (M ++ S ++ R).Nodup := by
      rw [List.nodup_append]
      refine ⟨List.nodup_append.mpr ⟨hndM, hndS, hMS⟩, hndR, ?_⟩
      intro x hx y hy hxy
      cases List.mem_append.mp hx with
      | inl h => exact hMR x h y hy hxy
      | inr h => exact hSR x h y hy hxy
    apply perm_of_nodup_iff hndP hndMSR
    intro x
    simp only [M, R, List.mem_append, List.mem_filter, Bool.and_eq_true,
               Bool.not_eq_true', decide_eq_false_iff_not]
    constructor
    · intro hx
      by_cases hm : isMersenneBool x = true
      · exact Or.inl (Or.inl ⟨hx, hm⟩)
      · have hmf : isMersenneBool x = false := Bool.eq_false_iff.mpr hm
        by_cases hs : x ∈ S
        · exact Or.inl (Or.inr hs)
        · exact Or.inr ⟨hx, hmf, hs⟩
    · intro h
      rcases h with (⟨hx, _⟩ | hs) | ⟨hx, _, _⟩
      · exact hx
      · exact (hSP x hs).1
      · exact hx
  have hR_le : (R.map (fun p => F (p + 1))).prod ≤ (R.map (fun p => p - 1)).prod :=
    list_prod_map_le (fun p hp => by
      simp only [R, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at hp
      exact F_non_mersenne_le (hP p hp.1).1 (hP p hp.1).2 hp.2.1)
  have hR_den_pos : 0 < (R.map (fun p => p - 1)).prod :=
    list_prod_pos (fun x hx => by
      rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
      simp only [R, List.mem_filter] at hp; have := (hP p hp.1).1.two_le; omega)
  have hF_split : F k * 2 * 2 ^ a * (M.map (fun p => p - 1)).prod * (S.map (fun p => p - 1)).prod ≤
      F (2 ^ a + 1) * (2 * (M.map (fun p => F (p + 1))).prod) * (S.map (fun p => F (p + 1))).prod := by
    have hnumP : (P.map (fun p => F (p + 1))).prod =
        (M.map (fun p => F (p + 1))).prod * (S.map (fun p => F (p + 1))).prod * (R.map (fun p => F (p + 1))).prod := by
      rw [perm_prod_eq (hpermP.map _), List.map_append, List.map_append, List.prod_append, List.prod_append]
    have hdenP : (P.map (fun p => p - 1)).prod =
        (M.map (fun p => p - 1)).prod * (S.map (fun p => p - 1)).prod * (R.map (fun p => p - 1)).prod := by
      rw [perm_prod_eq (hpermP.map _), List.map_append, List.map_append, List.prod_append, List.prod_append]
    rw [hnumP, hdenP] at hF_id
    have h2id : F k * 2 * 2 ^ a * ((M.map (fun p => p - 1)).prod * (S.map (fun p => p - 1)).prod) * (R.map (fun p => p - 1)).prod =
        F (2 ^ a + 1) * (2 * (M.map (fun p => F (p + 1))).prod * (S.map (fun p => F (p + 1))).prod) * (R.map (fun p => F (p + 1))).prod := by
      calc F k * 2 * 2 ^ a * ((M.map (fun p => p - 1)).prod * (S.map (fun p => p - 1)).prod) * (R.map (fun p => p - 1)).prod
          = 2 * (F k * 2 ^ a * ((M.map (fun p => p - 1)).prod * (S.map (fun p => p - 1)).prod * (R.map (fun p => p - 1)).prod)) := by
            simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
        _ = 2 * (F (2 ^ a + 1) * ((M.map (fun p => F (p + 1))).prod * (S.map (fun p => F (p + 1))).prod * (R.map (fun p => F (p + 1))).prod)) := by
            rw [← hF_id]
        _ = F (2 ^ a + 1) * (2 * (M.map (fun p => F (p + 1))).prod * (S.map (fun p => F (p + 1))).prod) * (R.map (fun p => F (p + 1))).prod := by
            simp only [Nat.mul_assoc, Nat.mul_left_comm]
    have hle_R : F k * 2 * 2 ^ a * ((M.map (fun p => p - 1)).prod * (S.map (fun p => p - 1)).prod) * (R.map (fun p => p - 1)).prod ≤
        F (2 ^ a + 1) * (2 * (M.map (fun p => F (p + 1))).prod * (S.map (fun p => F (p + 1))).prod) * (R.map (fun p => p - 1)).prod := by
      rw [h2id]; exact Nat.mul_le_mul_left _ hR_le
    have hcancel := Nat.le_of_mul_le_mul_right hle_R hR_den_pos
    simpa [Nat.mul_assoc] using hcancel
  have hMb := mersenne_bound_full M (nodup_filter _ hndP) (fun p hp => by
    simp only [M, List.mem_filter] at hp; exact ⟨(hP p hp.1).1, hp.2⟩)
  have hS_num_pos : 0 < (S.map (fun p => F (p + 1))).prod :=
    list_prod_pos (fun x hx => by rcases List.mem_map.mp hx with ⟨p, _, rfl⟩; exact F_pos (by omega))
  have hF2a_pos : 0 < F (2 ^ a + 1) := F_pos h2a_add_pos
  have hmul : (M.map (fun p => p - 1)).prod * (1250 * F k * 2 ^ a * (S.map (fun p => p - 1)).prod) <
      (M.map (fun p => p - 1)).prod * (3613 * F (2 ^ a + 1) * (S.map (fun p => F (p + 1))).prod) := by
    calc (M.map (fun p => p - 1)).prod * (1250 * F k * 2 ^ a * (S.map (fun p => p - 1)).prod)
        = 625 * (F k * 2 * 2 ^ a * (M.map (fun p => p - 1)).prod * (S.map (fun p => p - 1)).prod) := by
          rw [show (1250 : Nat) = 625 * 2 from rfl]
          simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      _ ≤ 625 * (F (2 ^ a + 1) * (2 * (M.map (fun p => F (p + 1))).prod) * (S.map (fun p => F (p + 1))).prod) :=
          Nat.mul_le_mul_left 625 hF_split
      _ = (F (2 ^ a + 1) * (S.map (fun p => F (p + 1))).prod) * (625 * (2 * (M.map (fun p => F (p + 1))).prod)) := by
          simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      _ < (F (2 ^ a + 1) * (S.map (fun p => F (p + 1))).prod) * (3613 * (M.map (fun p => p - 1)).prod) :=
          Nat.mul_lt_mul_of_pos_left hMb (Nat.mul_pos hF2a_pos hS_num_pos)
      _ = (M.map (fun p => p - 1)).prod * (3613 * F (2 ^ a + 1) * (S.map (fun p => F (p + 1))).prod) := by
          simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  exact Nat.lt_of_mul_lt_mul_left hmul

/-- Convenience form using `F(2^a + 1) <= 2^a` (since `2^a + 1 >= 3` is odd). -/
theorem unitary_master_ineq_simple {a k : Nat} {P S : List Nat}
    (ha : 1 ≤ a) (hk : 1 ≤ k) (hndP : P.Nodup) (hP : ∀ p ∈ P, IsPrime p ∧ p % 2 = 1)
    (heq : (2 ^ a + 1) * (P.map (· + 1)).prod = k * 2 ^ a * P.prod)
    (hndS : S.Nodup) (hSP : ∀ p ∈ S, p ∈ P ∧ isMersenneBool p = false) :
    1250 * F k * (S.map (fun p => p - 1)).prod < 3613 * (S.map (fun p => F (p + 1))).prod := by
  have h := unitary_master_ineq_subset ha hk hndP hP heq hndS hSP
  have h2a_ge3 : 3 ≤ 2 ^ a + 1 := by
    have : 2 ≤ 2 ^ a := by
      calc 2 = 2 ^ 1 := by decide
        _ ≤ 2 ^ a := Nat.pow_le_pow_right (by omega) ha
    omega
  have h2a_odd : (2 ^ a + 1) % 2 = 1 := by
    rcases two_pow_even_extract a ha with ⟨c, hc⟩; omega
  have hF2a_le : F (2 ^ a + 1) ≤ 2 ^ a := by
    have := F_odd_le_sub_one h2a_ge3 h2a_odd
    omega
  have hlt : 2 ^ a * (1250 * F k * (S.map (fun p => p - 1)).prod) <
      2 ^ a * (3613 * (S.map (fun p => F (p + 1))).prod) := by
    calc 2 ^ a * (1250 * F k * (S.map (fun p => p - 1)).prod)
        = 1250 * F k * 2 ^ a * (S.map (fun p => p - 1)).prod := by
          simp only [Nat.mul_assoc, Nat.mul_left_comm]
      _ < 3613 * F (2 ^ a + 1) * (S.map (fun p => F (p + 1))).prod := h
      _ ≤ 3613 * 2 ^ a * (S.map (fun p => F (p + 1))).prod :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3613 hF2a_le)
      _ = 2 ^ a * (3613 * (S.map (fun p => F (p + 1))).prod) := by
          simp only [Nat.mul_assoc, Nat.mul_left_comm]
  exact Nat.lt_of_mul_lt_mul_left hlt

/-- Specialized master inequality when `3 ∉ P`. -/
theorem unitary_master_ineq_no3 {a k : Nat} {P : List Nat}
    (ha : 1 ≤ a) (hk : 1 ≤ k) (hndP : P.Nodup) (hP : ∀ p ∈ P, IsPrime p ∧ p % 2 = 1)
    (heq : (2 ^ a + 1) * (P.map (· + 1)).prod = k * 2 ^ a * P.prod)
    (hno3 : 3 ∉ P) : 2500 * F k < 3613 := by
  have h2a_add_pos : 1 ≤ 2 ^ a + 1 := Nat.succ_le_succ (Nat.zero_le _)
  have hP_pos : 1 ≤ P.prod := list_prod_pos (fun p hp => (hP p hp).1.pos)
  have hP1_pos : 1 ≤ (P.map (· + 1)).prod := list_prod_pos (fun x hx => by
    rcases List.mem_map.mp hx with ⟨p, _, rfl⟩; omega)
  have hF_id : F (2 ^ a + 1) * (P.map (fun p => F (p + 1))).prod =
      F k * 2 ^ a * (P.map (fun p => p - 1)).prod := by
    have hL : F ((2 ^ a + 1) * (P.map (· + 1)).prod) =
        F (2 ^ a + 1) * (P.map (fun p => F (p + 1))).prod := by
      rw [F_mul h2a_add_pos hP1_pos, F_list_prod (fun x hx => by
        rcases List.mem_map.mp hx with ⟨p, _, rfl⟩; omega), List.map_map]; rfl
    have hR : F (k * 2 ^ a * P.prod) = F k * 2 ^ a * (P.map (fun p => p - 1)).prod := by
      rw [F_mul (Nat.mul_pos hk (Nat.pow_pos (by omega))) hP_pos,
          F_mul hk (Nat.pow_pos (by omega)), F_pow_two,
          F_list_prod (fun p hp => (hP p hp).1.pos)]
      rw [List.map_congr_left (fun p hp => F_odd_prime (hP p hp).1 (hP p hp).2)]
    rw [← hL, heq, hR]
  let M := P.filter isMersenneBool
  let R := P.filter (fun p => !isMersenneBool p)
  have hpermP : List.Perm P (M ++ R) := by
    apply perm_of_nodup_iff hndP (List.nodup_append.mpr ⟨nodup_filter _ hndP, nodup_filter _ hndP,
      fun x hx y hy h => by subst h; simp only [List.mem_filter, Bool.not_eq_true'] at hx hy; rw [hx.2] at hy; cases hy.2⟩)
    intro x
    simp only [List.mem_append, List.mem_filter, Bool.not_eq_true']
    constructor
    · intro hx; cases h : isMersenneBool x
      · exact Or.inr ⟨hx, rfl⟩
      · exact Or.inl ⟨hx, rfl⟩
    · intro h; rcases h with ⟨hx, _⟩ | ⟨hx, _⟩ <;> exact hx
  have hR_le : (R.map (fun p => F (p + 1))).prod ≤ (R.map (fun p => p - 1)).prod :=
    list_prod_map_le (fun p hp => by
      simp only [R, List.mem_filter, Bool.not_eq_true'] at hp
      exact F_non_mersenne_le (hP p hp.1).1 (hP p hp.1).2 hp.2)
  have hR_den_pos : 0 < (R.map (fun p => p - 1)).prod :=
    list_prod_pos (fun x hx => by
      rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
      simp only [R, List.mem_filter] at hp; have := (hP p hp.1).1.two_le; omega)
  have hno3M : 3 ∉ M := fun h => hno3 (List.mem_filter.mp h).1
  have hMb := mersenne_bound_no3 M (nodup_filter _ hndP)
    (fun p hp => by simp only [M, List.mem_filter] at hp; exact ⟨(hP p hp.1).1, hp.2⟩) hno3M
  have h2a_ge3 : 3 ≤ 2 ^ a + 1 := by
    have : 2 ≤ 2 ^ a := by
      calc 2 = 2 ^ 1 := by decide
        _ ≤ 2 ^ a := Nat.pow_le_pow_right (by omega) ha
    omega
  have h2a_odd : (2 ^ a + 1) % 2 = 1 := by
    rcases two_pow_even_extract a ha with ⟨c, hc⟩; omega
  have hF2a_le : F (2 ^ a + 1) ≤ 2 ^ a := by
    have := F_odd_le_sub_one h2a_ge3 h2a_odd; omega
  have hF_split : F k * 2 * 2 ^ a * (M.map (fun p => p - 1)).prod ≤
      2 ^ a * (2 * (M.map (fun p => F (p + 1))).prod) := by
    rw [perm_prod_eq (hpermP.map (fun p => F (p + 1))), perm_prod_eq (hpermP.map (fun p => p - 1)),
        List.map_append, List.map_append, List.prod_append, List.prod_append] at hF_id
    have hstep : F k * 2 * 2 ^ a * (M.map (fun p => p - 1)).prod * (R.map (fun p => p - 1)).prod ≤
        2 ^ a * (2 * (M.map (fun p => F (p + 1))).prod) * (R.map (fun p => p - 1)).prod := by
      calc F k * 2 * 2 ^ a * (M.map (fun p => p - 1)).prod * (R.map (fun p => p - 1)).prod
          = 2 * (F k * 2 ^ a * ((M.map (fun p => p - 1)).prod * (R.map (fun p => p - 1)).prod)) := by
            simp only [Nat.mul_assoc, Nat.mul_left_comm]
        _ = 2 * (F (2 ^ a + 1) * ((M.map (fun p => F (p + 1))).prod * (R.map (fun p => F (p + 1))).prod)) := by
            rw [← hF_id]
        _ ≤ 2 * (2 ^ a * ((M.map (fun p => F (p + 1))).prod * (R.map (fun p => p - 1)).prod)) :=
            Nat.mul_le_mul_left 2 (Nat.mul_le_mul hF2a_le (Nat.mul_le_mul_left _ hR_le))
        _ = 2 ^ a * (2 * (M.map (fun p => F (p + 1))).prod) * (R.map (fun p => p - 1)).prod := by
            simp only [Nat.mul_assoc, Nat.mul_left_comm]
    exact Nat.le_of_mul_le_mul_right hstep hR_den_pos
  have hF_drop2a : 2 * F k * (M.map (fun p => p - 1)).prod ≤ 2 * (M.map (fun p => F (p + 1))).prod := by
    have h2 : 2 ^ a * (2 * F k * (M.map (fun p => p - 1)).prod) ≤
        2 ^ a * (2 * (M.map (fun p => F (p + 1))).prod) := by
      simpa [Nat.mul_assoc, Nat.mul_left_comm] using hF_split
    exact Nat.le_of_mul_le_mul_left h2 (Nat.pow_pos (by omega))
  have hmul : (M.map (fun p => p - 1)).prod * (2500 * F k) <
      (M.map (fun p => p - 1)).prod * 3613 := by
    calc (M.map (fun p => p - 1)).prod * (2500 * F k)
        = 1250 * (2 * F k * (M.map (fun p => p - 1)).prod) := by
          rw [show (2500 : Nat) = 1250 * 2 from rfl]
          simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      _ ≤ 1250 * (2 * (M.map (fun p => F (p + 1))).prod) := Nat.mul_le_mul_left 1250 hF_drop2a
      _ < 3613 * (M.map (fun p => p - 1)).prod := hMb
      _ = (M.map (fun p => p - 1)).prod * 3613 := Nat.mul_comm _ _
  exact Nat.lt_of_mul_lt_mul_left hmul

/-- If `a = 0`, then `k = 1` and `P = []` (so `n = 1`). -/
theorem a_zero_forces_one {k : Nat} {P : List Nat}
    (hk : 1 ≤ k) (hP : ∀ p ∈ P, IsPrime p ∧ p % 2 = 1)
    (heq : (P.map (· + 1)).prod = k * P.prod) : k = 1 ∧ P = [] := by
  cases P with
  | nil =>
    simp only [List.map_nil, List.prod_nil, Nat.mul_one] at heq
    exact ⟨heq.symm, rfl⟩
  | cons p₀ t =>
    exfalso
    have h2dvd_gen : ∀ L : List Nat, (∀ p ∈ L, IsPrime p ∧ p % 2 = 1) →
        2 ^ L.length ∣ (L.map (· + 1)).prod := by
      intro L hL
      induction L with
      | nil => simp
      | cons p r ih =>
        simp only [List.length_cons, List.map_cons, List.prod_cons, Nat.pow_succ]
        have h2p : 2 ∣ p + 1 := by have := (hL p (by simp)).2; omega
        rw [Nat.mul_comm (2 ^ r.length) 2]
        exact Nat.mul_dvd_mul h2p (ih (fun q hq => hL q (by simp [hq])))
    have hodd_gen : ∀ L : List Nat, (∀ p ∈ L, IsPrime p ∧ p % 2 = 1) → L.prod % 2 = 1 := by
      intro L hL
      induction L with
      | nil => simp
      | cons p r ih =>
        simp only [List.prod_cons]
        have hp := (hL p (by simp)).2
        have hr := ih (fun q hq => hL q (by simp [hq]))
        rw [Nat.mul_mod, hp, hr]
    have h34_gen : ∀ L : List Nat, (∀ p ∈ L, IsPrime p ∧ p % 2 = 1) →
        3 ^ L.length * (L.map (· + 1)).prod ≤ 4 ^ L.length * L.prod := by
      intro L hL
      induction L with
      | nil => simp
      | cons p r ih =>
        simp only [List.length_cons, List.map_cons, List.prod_cons, Nat.pow_succ]
        have hp3 : 3 ≤ p := by have := (hL p (by simp)).1.two_le; have := (hL p (by simp)).2; omega
        have h1 : 3 * (p + 1) ≤ 4 * p := by omega
        have hih := ih (fun q hq => hL q (by simp [hq]))
        calc 3 ^ r.length * 3 * ((p + 1) * (r.map (· + 1)).prod)
            = (3 * (p + 1)) * (3 ^ r.length * (r.map (· + 1)).prod) := by
              simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
          _ ≤ (4 * p) * (4 ^ r.length * r.prod) := Nat.mul_le_mul h1 hih
          _ = 4 ^ r.length * 4 * (p * r.prod) := by
              simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    have h2pow_cancel : ∀ e x y : Nat, y % 2 = 1 → 2 ^ e ∣ x * y → 2 ^ e ∣ x := by
      intro e
      induction e with
      | zero => intro x _ _ _; exact Nat.one_dvd x
      | succ e' ih =>
        intro x y hy hd'
        have h2_xy : 2 ∣ x * y :=
          Nat.dvd_trans (by rw [Nat.pow_succ]; exact Nat.dvd_mul_left 2 _) hd'
        have h2x : 2 ∣ x := by
          rcases isPrime_two.dvd_mul h2_xy with h | h
          · exact h
          · rcases h with ⟨c, hc⟩; omega
        rcases h2x with ⟨x', rfl⟩
        have hsub : 2 ^ e' ∣ x' * y := by
          rcases hd' with ⟨q, hq⟩
          refine ⟨q, ?_⟩
          have : 2 * (x' * y) = 2 * (2 ^ e' * q) := by
            calc 2 * (x' * y) = 2 * x' * y := by rw [Nat.mul_assoc]
              _ = 2 ^ (e' + 1) * q := hq
              _ = 2 * (2 ^ e' * q) := by rw [Nat.pow_succ, Nat.mul_comm (2 ^ e') 2, Nat.mul_assoc]
          exact Nat.eq_of_mul_eq_mul_left (by omega) this
        rcases ih x' y hy hsub with ⟨q, rfl⟩
        exact ⟨q, by rw [Nat.pow_succ]; simp only [Nat.mul_assoc, Nat.mul_left_comm]⟩
    have h2dvd_k : 2 ^ (p₀ :: t).length ∣ k :=
      h2pow_cancel _ k (p₀ :: t).prod (hodd_gen _ hP) (heq ▸ h2dvd_gen _ hP)
    have hk_ge : 2 ^ (p₀ :: t).length ≤ k := Nat.le_of_dvd hk h2dvd_k
    have h34 := h34_gen (p₀ :: t) hP
    rw [heq] at h34
    have hP_pos : 0 < (p₀ :: t).prod := list_prod_pos (fun p hp => (hP p hp).1.pos)
    have hk_le : 3 ^ (p₀ :: t).length * k ≤ 4 ^ (p₀ :: t).length := by
      have : (p₀ :: t).prod * (3 ^ (p₀ :: t).length * k) ≤ (p₀ :: t).prod * 4 ^ (p₀ :: t).length := by
        simpa [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using h34
      exact Nat.le_of_mul_le_mul_left this hP_pos
    have hpow_lt : 4 ^ (p₀ :: t).length < 6 ^ (p₀ :: t).length := by
      have hgen : ∀ n : Nat, 1 ≤ n → 4 ^ n < 6 ^ n := by
        intro n hn
        induction n with
        | zero => omega
        | succ r ih =>
          by_cases hr : r = 0
          · subst hr; decide
          · have ih' := ih (by omega)
            calc 4 ^ (r + 1) = 4 ^ r * 4 := Nat.pow_succ 4 r
              _ < 6 ^ r * 6 := Nat.mul_lt_mul_of_lt_of_lt ih' (by decide)
              _ = 6 ^ (r + 1) := (Nat.pow_succ 6 r).symm
      exact hgen _ (by simp)
    have h6 : 6 ^ (p₀ :: t).length = 3 ^ (p₀ :: t).length * 2 ^ (p₀ :: t).length := by
      rw [← Nat.mul_pow]
    have hle6 : 6 ^ (p₀ :: t).length ≤ 3 ^ (p₀ :: t).length * k := by
      rw [h6]; exact Nat.mul_le_mul_left _ hk_ge
    omega

theorem k_values_of_F_le_2 {k : Nat} (_hk : 1 ≤ k) (hFk : F k ≤ 2) :
    k ≤ 2 ∨ k = 3 := by
  by_cases hle2 : k ≤ 2
  · exact Or.inl hle2
  · by_cases h3 : k = 3
    · exact Or.inr h3
    · exfalso
      have hk4 : 4 ≤ k := by omega
      have h4 : 3 ≤ F k := by
        have hp : IsPrime (minFac k) := minFac_prime (by omega)
        rcases minFac_dvd (by omega : 2 ≤ k) with ⟨q, hq⟩
        have hq_pos : 1 ≤ q := by
          by_cases h0 : q = 0
          · subst h0; simp at hq; omega
          · omega
        have hFk_eq : F k = F (minFac k) * F q := by
          calc F k = F (minFac k * q) := by rw [← hq]
            _ = F (minFac k) * F q := F_mul hp.pos hq_pos
        have hFp_ge2 : 2 ≤ F (minFac k) := by
          by_cases h2 : minFac k = 2
          · rw [h2, F_two]; decide
          · have hodd : minFac k % 2 = 1 := by
              by_cases he : minFac k % 2 = 0
              · have h2d : 2 ∣ minFac k := by omega
                have := isPrime_two.dvd_prime hp h2d; omega
              · omega
            rw [F_odd_prime hp hodd]
            have := hp.two_le; omega
        by_cases hq1 : q = 1
        · subst hq1; simp only [Nat.mul_one] at hq
          have hpk : IsPrime k := hq ▸ hp
          have hk_odd : k % 2 = 1 := by
            by_cases he : k % 2 = 0
            · have h2d : 2 ∣ k := by omega
              have := isPrime_two.dvd_prime hpk h2d; omega
            · omega
          have hFk_sub : F k = k - 1 := F_odd_prime hpk hk_odd
          omega
        · have hq2 : 2 ≤ q := by omega
          have hFq_ge2 : 2 ≤ F q := by
            have hpq : IsPrime (minFac q) := minFac_prime hq2
            rcases minFac_dvd hq2 with ⟨r, hr⟩
            have hr_pos : 1 ≤ r := by
              by_cases h0 : r = 0
              · subst h0; simp at hr; omega
              · omega
            have hFq_eq : F q = F (minFac q) * F r := by
              calc F q = F (minFac q * r) := by rw [← hr]
                _ = F (minFac q) * F r := F_mul hpq.pos hr_pos
            have hFpq : 2 ≤ F (minFac q) := by
              by_cases h2 : minFac q = 2
              · rw [h2, F_two]; decide
              · have hodd : minFac q % 2 = 1 := by
                  by_cases he : minFac q % 2 = 0
                  · have h2d : 2 ∣ minFac q := by omega
                    have := isPrime_two.dvd_prime hpq h2d; omega
                  · omega
                rw [F_odd_prime hpq hodd]; have := hpq.two_le; omega
            have hFr : 1 ≤ F r := F_pos hr_pos
            rw [hFq_eq]
            exact Nat.le_trans hFpq (Nat.le_mul_of_pos_right _ hFr)
          rw [hFk_eq]
          calc 3 ≤ 4 := by decide
            _ = 2 * 2 := by decide
            _ ≤ F (minFac k) * F q := Nat.mul_le_mul hFp_ge2 hFq_ge2
      omega

theorem F_concrete_values_u :
    F 2 = 2 ∧ F 3 = 2 ∧ F 6 = 4 ∧ F 12 = 8 ∧ F 24 = 16 ∧ F 30 = 16 ∧ F 42 = 24 ∧ F 48 = 32 := by
  have hF2 : F 2 = 2 := F_two
  have hF3 : F 3 = 2 := F_odd_prime isPrime_3 (by decide)
  have hF5 : F 5 = 4 := F_odd_prime isPrime_5 (by decide)
  have hF7 : F 7 = 6 := F_odd_prime isPrime_7 (by decide)
  have hF6 : F 6 = 4 := by rw [show (6 : Nat) = 2 * 3 from rfl, F_mul (by omega) (by omega), hF2, hF3]
  have hF12 : F 12 = 8 := by rw [show (12 : Nat) = 2 * 6 from rfl, F_mul (by omega) (by omega), hF2, hF6]
  have hF24 : F 24 = 16 := by rw [show (24 : Nat) = 2 * 12 from rfl, F_mul (by omega) (by omega), hF2, hF12]
  have hF30 : F 30 = 16 := by rw [show (30 : Nat) = 6 * 5 from rfl, F_mul (by omega) (by omega), hF6, hF5]
  have hF42 : F 42 = 24 := by rw [show (42 : Nat) = 6 * 7 from rfl, F_mul (by omega) (by omega), hF6, hF7]
  have hF48 : F 48 = 32 := by rw [show (48 : Nat) = 2 * 24 from rfl, F_mul (by omega) (by omega), hF2, hF24]
  exact ⟨hF2, hF3, hF6, hF12, hF24, hF30, hF42, hF48⟩

theorem two_pow_dvd_prod_add_one (P : List Nat) (hP : ∀ p ∈ P, IsPrime p ∧ p % 2 = 1) :
    2 ^ P.length ∣ (P.map (· + 1)).prod := by
  induction P with
  | nil => simp
  | cons p r ih =>
    simp only [List.length_cons, List.map_cons, List.prod_cons, Nat.pow_succ]
    have h2p : 2 ∣ p + 1 := by have := (hP p (by simp)).2; omega
    rw [Nat.mul_comm (2 ^ r.length) 2]
    exact Nat.mul_dvd_mul h2p (ih (fun q hq => hP q (by simp [hq])))

theorem odd_prod_of_odd (P : List Nat) (hP : ∀ p ∈ P, IsPrime p ∧ p % 2 = 1) :
    P.prod % 2 = 1 := by
  induction P with
  | nil => simp
  | cons p r ih =>
    simp only [List.prod_cons]
    have hp := (hP p (by simp)).2
    have hr := ih (fun q hq => hP q (by simp [hq]))
    rw [Nat.mul_mod, hp, hr]

theorem two_pow_cancel_odd {e x y : Nat} (hy : y % 2 = 1) (hd : 2 ^ e ∣ x * y) : 2 ^ e ∣ x := by
  induction e generalizing x with
  | zero => exact Nat.one_dvd x
  | succ e' ih =>
    have h2_xy : 2 ∣ x * y :=
      Nat.dvd_trans (by rw [Nat.pow_succ]; exact Nat.dvd_mul_left 2 _) hd
    have h2x : 2 ∣ x := by
      rcases isPrime_two.dvd_mul h2_xy with h | h
      · exact h
      · omega
    rcases h2x with ⟨x', rfl⟩
    have hsub : 2 ^ e' ∣ x' * y := by
      rcases hd with ⟨q, hq⟩
      refine ⟨q, ?_⟩
      have : 2 * (x' * y) = 2 * (2 ^ e' * q) := by
        calc 2 * (x' * y) = 2 * x' * y := by rw [Nat.mul_assoc]
          _ = 2 ^ (e' + 1) * q := hq
          _ = 2 * (2 ^ e' * q) := by rw [Nat.pow_succ, Nat.mul_comm (2 ^ e') 2, Nat.mul_assoc]
      exact Nat.eq_of_mul_eq_mul_left (by omega) this
    rcases ih hsub with ⟨q, rfl⟩
    exact ⟨q, by rw [Nat.pow_succ]; simp only [Nat.mul_assoc, Nat.mul_left_comm]⟩

private theorem arith_u_110_q {q : Nat} (hq109 : 109 ≤ q) (h5 : 5 ∣ q + 1) (h11 : 11 ∣ q + 1)
    (hm : 1250 * 2 * ((11 - 1) * (q - 1)) < 3613 * (F (11 + 1) * F (q + 1))) :
    False := by
  have hF12 : F (11 + 1) = 8 := by rw [show (11 + 1 : Nat) = 12 from rfl]; exact F_concrete_values_u.2.2.2.1
  have hdrop := F_dvd_drop_two isPrime_5 (by decide) isPrime_11 (by decide) (by decide) h5 h11 (by omega)
  have h27 : 27 * F (q + 1) ≤ 20 * (q - 1) := by omega
  rw [hF12] at hm
  have hmul : 27 * (1250 * 2 * (10 * (q - 1))) < 27 * (3613 * (8 * F (q + 1))) :=
    Nat.mul_lt_mul_of_pos_left hm (by omega)
  have hbound : 27 * (3613 * (8 * F (q + 1))) ≤ 3613 * 8 * 20 * (q - 1) := by
    calc 27 * (3613 * (8 * F (q + 1)))
        = 3613 * 8 * (27 * F (q + 1)) := by simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      _ ≤ 3613 * 8 * (20 * (q - 1)) := Nat.mul_le_mul_left _ h27
      _ = 3613 * 8 * 20 * (q - 1) := by simp only [Nat.mul_assoc]
  have hcontr : (27 * 1250 * 2 * 10) * (q - 1) < (3613 * 8 * 20) * (q - 1) := by
    calc (27 * 1250 * 2 * 10) * (q - 1)
        = 27 * (1250 * 2 * (10 * (q - 1))) := by simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      _ < 3613 * 8 * 20 * (q - 1) := Nat.lt_of_lt_of_le hmul hbound
  have := Nat.lt_of_mul_lt_mul_right hcontr
  omega

/-- Main non-existence theorem for `k = 3`: no flat unitary 3-perfect number exists. -/
theorem not_k_eq_3 {a : Nat} {P : List Nat}
    (ha : 1 ≤ a) (hndP : P.Nodup) (hP : ∀ p ∈ P, IsPrime p ∧ p % 2 = 1)
    (heq : (2 ^ a + 1) * (P.map (· + 1)).prod = 3 * 2 ^ a * P.prod) : False := by
  have hF3 : F 3 = 2 := F_odd_prime isPrime_3 (by decide)
  have h2a_odd : (2 ^ a + 1) % 2 = 1 := by
    rcases two_pow_even_extract a ha with ⟨c, hc⟩; omega
  -- Step 1: 3 ∈ P
  have h3P : 3 ∈ P := by
    apply Classical.byContradiction; intro hno3
    have h := unitary_master_ineq_no3 ha (by omega) hndP hP heq hno3
    rw [hF3] at h; omega
  -- Step 2: a is even
  have ha_even : a % 2 = 0 := by
    apply Classical.byContradiction; intro ha_odd
    have ha1 : a % 2 = 1 := by omega
    by_cases ha_eq1 : a = 1
    · subst ha_eq1
      have h2dvd := two_pow_dvd_prod_add_one P hP
      have hrew : (P.map (· + 1)).prod = 2 * P.prod := by
        simp only [Nat.pow_one] at heq
        have : 3 * (P.map (· + 1)).prod = 3 * (2 * P.prod) := by
          rw [heq]; simp only [Nat.mul_assoc]
        exact Nat.eq_of_mul_eq_mul_left (by omega) this
      have h2k : 2 ^ P.length ∣ 2 := two_pow_cancel_odd (odd_prod_of_odd P hP) (hrew ▸ h2dvd)
      have hlen_le : P.length ≤ 1 := by
        have hle : 2 ^ P.length ≤ 2 := Nat.le_of_dvd (by omega) h2k
        by_cases hgt : 2 ≤ P.length
        · have : 4 ≤ 2 ^ P.length := by
            calc 4 = 2 ^ 2 := by decide
              _ ≤ 2 ^ P.length := Nat.pow_le_pow_right (by omega) hgt
          omega
        · omega
      have hP_eq : P = [3] := by
        cases P with
        | nil => cases h3P
        | cons p t =>
          cases t with
          | nil =>
            simp only [List.mem_cons, List.not_mem_nil, or_false] at h3P
            subst h3P; rfl
          | cons q r => simp at hlen_le
      rw [hP_eq] at hrew; simp at hrew
    · have ha3 : 3 ≤ a := by omega
      have h3dvd : 3 ∣ 2 ^ a + 1 := three_dvd_two_pow_odd_add_one ha1
      have hgt3 : 3 < 2 ^ a + 1 := by
        have : 8 ≤ 2 ^ a := by
          calc 8 = 2 ^ 3 := by decide
            _ ≤ 2 ^ a := Nat.pow_le_pow_right (by omega) ha3
        omega
      have hdrop := F_odd_dvd_drop_sharp isPrime_3 (by decide) h3dvd hgt3 h2a_odd
      have hdrop' : 3 * F (2 ^ a + 1) ≤ 2 * 2 ^ a := by omega
      have hm := unitary_master_ineq_subset ha (by omega) hndP hP heq List.nodup_nil (fun _ h => by cases h)
      simp only [List.map_nil, List.prod_nil, Nat.mul_one, hF3] at hm
      have hmul : 2 ^ a * 7500 < 2 ^ a * 7226 := by
        calc 2 ^ a * 7500 = 3 * (1250 * 2 * 2 ^ a) := by
              rw [show (7500 : Nat) = 3 * (1250 * 2) from rfl]
              simp only [Nat.mul_left_comm, Nat.mul_comm]
          _ < 3 * (3613 * F (2 ^ a + 1)) := Nat.mul_lt_mul_of_pos_left hm (by omega)
          _ = 3613 * (3 * F (2 ^ a + 1)) := by simp only [Nat.mul_left_comm]
          _ ≤ 3613 * (2 * 2 ^ a) := Nat.mul_le_mul_left 3613 hdrop'
          _ = 2 ^ a * 7226 := by
              rw [show (7226 : Nat) = 2 * 3613 from rfl]
              simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      have := Nat.lt_of_mul_lt_mul_left hmul; omega
  -- Step 3: Restrict Q = {p ∈ P : p >= 5, 3 | p + 1}
  let Q := P.filter (fun p => decide (5 ≤ p ∧ 3 ∣ p + 1))
  have hQ_nd : Q.Nodup := nodup_filter _ hndP
  have hQ_not9 : ∀ p ∈ Q, ¬ 9 ∣ p + 1 := by
    intro p hp h9
    simp only [Q, List.mem_filter, decide_eq_true_eq] at hp
    have hodd := (hP p hp.1).2
    have hp17 : 17 ≤ p := by
      have h2 : 2 ∣ p + 1 := by omega
      have h18 : 18 ∣ p + 1 := by
        rcases h9 with ⟨c, hc⟩
        have hc2 : 2 ∣ c := by
          have : 2 ∣ 9 * c := hc ▸ h2
          rcases isPrime_two.dvd_mul this with h | h
          · omega
          · exact h
        rcases hc2 with ⟨c', rfl⟩
        exact ⟨c', by omega⟩
      have := Nat.le_of_dvd (by omega) h18; omega
    have hdrop := F_dvd_drop_sq isPrime_3 (by decide) h9 (by omega)
    have hnm := non_mersenne_of_odd_prime_dvd isPrime_3 (by decide) hp.2.2
    have hm := unitary_master_ineq_simple ha (by omega) hndP hP heq (nodup_singleton p)
      (fun x hx => by simp at hx; subst hx; exact ⟨hp.1, hnm⟩)
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, Nat.mul_one, hF3] at hm
    have h2F : 2 * F (p + 1) ≤ p - 1 := by omega
    omega
  have hQ_sub : ∀ p ∈ Q, p ∈ [5, 11, 23, 47] := by
    intro p hp
    have hnot9 := hQ_not9 p hp
    simp only [Q, List.mem_filter, decide_eq_true_eq] at hp
    have hpr := (hP p hp.1).1
    have hodd := (hP p hp.1).2
    have hnm := non_mersenne_of_odd_prime_dvd isPrime_3 (by decide) hp.2.2
    have hm := unitary_master_ineq_simple ha (by omega) hndP hP heq (nodup_singleton p)
      (fun x hx => by simp at hx; subst hx; exact ⟨hp.1, hnm⟩)
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, Nat.mul_one, hF3] at hm
    have hp59 : p < 59 := by
      apply Classical.byContradiction; intro hge
      have hdrop := F_dvd_drop_one isPrime_3 (by decide) hp.2.2 (by omega)
      have h29 : 29 * F (p + 1) ≤ 20 * (p - 1) := by omega
      have hmul : 29 * (1250 * 2 * (p - 1)) < 29 * (3613 * F (p + 1)) :=
        Nat.mul_lt_mul_of_pos_left hm (by omega)
      have hbound : 29 * (3613 * F (p + 1)) ≤ 3613 * 20 * (p - 1) := by
        calc 29 * (3613 * F (p + 1))
            = 3613 * (29 * F (p + 1)) := by simp only [Nat.mul_left_comm]
          _ ≤ 3613 * (20 * (p - 1)) := Nat.mul_le_mul_left 3613 h29
          _ = 3613 * 20 * (p - 1) := by rw [Nat.mul_assoc]
      have hcontr : (29 * 1250 * 2) * (p - 1) < (3613 * 20) * (p - 1) := by
        calc (29 * 1250 * 2) * (p - 1) = 29 * (1250 * 2 * (p - 1)) := by simp only [Nat.mul_left_comm, Nat.mul_comm]
          _ < 3613 * 20 * (p - 1) := Nat.lt_of_lt_of_le hmul hbound
      have := Nat.lt_of_mul_lt_mul_right hcontr; omega
    have hcand : p = 5 ∨ p = 11 ∨ p = 23 ∨ p = 29 ∨ p = 35 ∨ p = 41 ∨ p = 47 := by
      have := hp.2.1; have := hp.2.2; omega
    have ⟨_, _, _, _, _, hF30, hF42, _⟩ := F_concrete_values_u
    rcases hcand with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide
    · decide
    · decide
    · rw [show (29 + 1 : Nat) = 30 from rfl, hF30] at hm; omega
    · exfalso; rcases hpr.2 5 ⟨7, rfl⟩ with x | x <;> omega
    · rw [show (41 + 1 : Nat) = 42 from rfl, hF42] at hm; omega
    · decide
  -- Step 4: v_3 forces 9 | prod(p + 1), hence Q.length >= 2.
  have h9dvd_prod : 9 ∣ (P.map (· + 1)).prod := by
    have h3P_dvd : 3 ∣ P.prod := list_prod_dvd_of_mem h3P
    have h9rhs : 9 ∣ 3 * 2 ^ a * P.prod := by
      rcases h3P_dvd with ⟨c, hc⟩
      exact ⟨2 ^ a * c, by rw [hc, show (9 : Nat) = 3 * 3 from rfl]; simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]⟩
    have h9lhs : 9 ∣ (2 ^ a + 1) * (P.map (· + 1)).prod := heq ▸ h9rhs
    have hnot3 : ¬ 3 ∣ 2 ^ a + 1 := lockout_unitary_3 ha_even
    have h3_dvd1 : 3 ∣ (P.map (· + 1)).prod :=
      dvd_mul_cancel_prime_left isPrime_3 hnot3 (Nat.dvd_trans ⟨3, rfl⟩ h9lhs)
    rcases h3_dvd1 with ⟨t, ht⟩
    have h3t : 3 ∣ (2 ^ a + 1) * t := by
      rcases h9lhs with ⟨u, hu⟩
      refine ⟨u, ?_⟩
      have : 3 * ((2 ^ a + 1) * t) = 3 * (3 * u) := by
        calc 3 * ((2 ^ a + 1) * t) = (2 ^ a + 1) * (3 * t) := by rw [Nat.mul_left_comm]
          _ = 9 * u := by rw [← ht]; exact hu
          _ = 3 * (3 * u) := by rw [← Nat.mul_assoc]
      exact Nat.eq_of_mul_eq_mul_left (by omega) this
    have h3_t : 3 ∣ t := dvd_mul_cancel_prime_left isPrime_3 hnot3 h3t
    rcases h3_t with ⟨u, rfl⟩
    exact ⟨u, by rw [ht]; omega⟩
  have hQ_len_ge2 : 2 ≤ Q.length := by
    have hpadic_le : ∀ L : List Nat, (∀ p ∈ L, p ∈ P) →
        3 ∣ (L.map (· + 1)).prod → ∃ p ∈ L, p ∈ Q := by
      intro L hLP hd
      induction L with
      | nil => simp at hd
      | cons p t ih =>
        simp only [List.map_cons, List.prod_cons] at hd
        rcases isPrime_3.dvd_mul hd with h | h
        · have hpP := hLP p (by simp)
          have hp5 : 5 ≤ p := by
            have := (hP p hpP).1.two_le; have := (hP p hpP).2
            by_cases h3 : p = 3
            · subst h3; omega
            · omega
          exact ⟨p, by simp, List.mem_filter.mpr ⟨hpP, decide_eq_true ⟨hp5, h⟩⟩⟩
        · rcases ih (fun q hq => hLP q (by simp [hq])) h with ⟨q, hqt, hqQ⟩
          exact ⟨q, by simp [hqt], hqQ⟩
    have h9_split : ∀ L : List Nat, L.Nodup → (∀ p ∈ L, p ∈ P) →
        9 ∣ (L.map (· + 1)).prod → ∃ p₁ p₂, p₁ ∈ L ∧ p₂ ∈ L ∧ p₁ ≠ p₂ ∧ p₁ ∈ Q ∧ p₂ ∈ Q := by
      intro L hnd hLP hd
      have h3 : 3 ∣ (L.map (· + 1)).prod := Nat.dvd_trans ⟨3, rfl⟩ hd
      rcases hpadic_le L hLP h3 with ⟨p₁, hp₁L, hp₁Q⟩
      have hperm := List.perm_cons_erase hp₁L
      have h9e : 9 ∣ (p₁ + 1) * ((L.erase p₁).map (· + 1)).prod := by
        rw [perm_prod_eq (hperm.map (· + 1)), List.map_cons, List.prod_cons] at hd; exact hd
      have hnot9 : ¬ 9 ∣ p₁ + 1 := hQ_not9 p₁ hp₁Q
      have h3p1 : 3 ∣ p₁ + 1 := (decide_eq_true_eq.mp (List.mem_filter.mp hp₁Q).2).2
      rcases h3p1 with ⟨c, hc⟩
      have hc_not3 : ¬ 3 ∣ c := fun h3c => hnot9 (by rcases h3c with ⟨d, rfl⟩; exact ⟨d, by omega⟩)
      have h3e : 3 ∣ c * ((L.erase p₁).map (· + 1)).prod := by
        rcases h9e with ⟨u, hu⟩
        refine ⟨u, ?_⟩
        have : 3 * (c * ((L.erase p₁).map (· + 1)).prod) = 3 * (3 * u) := by
          calc 3 * (c * ((L.erase p₁).map (· + 1)).prod)
              = (3 * c) * ((L.erase p₁).map (· + 1)).prod := by rw [Nat.mul_assoc]
            _ = 9 * u := by rw [← hc]; exact hu
            _ = 3 * (3 * u) := by rw [← Nat.mul_assoc]
        exact Nat.eq_of_mul_eq_mul_left (by omega) this
      have h3rest : 3 ∣ ((L.erase p₁).map (· + 1)).prod :=
        dvd_mul_cancel_prime_left isPrime_3 hc_not3 h3e
      rcases hpadic_le (L.erase p₁) (fun q hq => hLP q (hperm.symm.subset (by simp [hq]))) h3rest
        with ⟨p₂, hp₂e, hp₂Q⟩
      have hne : p₁ ≠ p₂ := by
        have hnd' := (List.Perm.nodup_iff hperm).mp hnd
        intro heq; subst heq; exact (List.nodup_cons.mp hnd').1 hp₂e
      exact ⟨p₁, p₂, hp₁L, hperm.symm.subset (by simp [hp₂e]), hne, hp₁Q, hp₂Q⟩
    rcases h9_split P hndP (fun _ h => h) h9dvd_prod with ⟨p₁, p₂, _, _, hne, hp₁Q, hp₂Q⟩
    have hperm1 := List.perm_cons_erase hp₁Q
    have hp₂e : p₂ ∈ Q.erase p₁ := by
      have hm := hperm1.subset hp₂Q
      cases List.mem_cons.mp hm with
      | inl h => exact absurd h.symm hne
      | inr h => exact h
    have hlen1 := hperm1.length_eq
    have hlen2 : 1 ≤ (Q.erase p₁).length := by
      cases h : Q.erase p₁ with
      | nil => rw [h] at hp₂e; cases hp₂e
      | cons _ _ => simp
    simp at hlen1; omega
  -- Step 5: 5 ∈ Q and ∃ p₂ ∈ Q with p₂ ∈ {11, 23, 47}
  have ⟨_, _, _, hF12, hF24, _, _, hF48⟩ := F_concrete_values_u
  have h5Q : 5 ∈ Q := by
    apply Classical.byContradiction; intro hno5
    have hQ1 : ∀ p ∈ Q, p ∈ [11, 23, 47] := by
      intro p hp
      have := hQ_sub p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this ⊢
      rcases this with rfl | rfl | rfl | rfl
      · exact absurd hp hno5
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    cases hQ : Q with
    | nil => rw [hQ] at hQ_len_ge2; simp at hQ_len_ge2
    | cons p₁ t =>
      cases t with
      | nil => rw [hQ] at hQ_len_ge2; simp at hQ_len_ge2
      | cons p₂ r =>
        have hp₁Q : p₁ ∈ Q := by rw [hQ]; simp
        have hp₂Q : p₂ ∈ Q := by rw [hQ]; simp
        have hne : p₁ ≠ p₂ := by
          have := hQ ▸ hQ_nd; exact fun h => (List.nodup_cons.mp this).1 (by simp [h])
        have hp₁P : p₁ ∈ P := (List.mem_filter.mp hp₁Q).1
        have hp₂P : p₂ ∈ P := (List.mem_filter.mp hp₂Q).1
        have hm := unitary_master_ineq_simple (S := [p₁, p₂]) ha (by omega) hndP hP heq
          (List.nodup_cons.mpr ⟨by simp only [List.mem_cons, List.not_mem_nil, or_false]; exact hne, nodup_singleton p₂⟩)
          (fun x hx => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl
            · exact ⟨hp₁P, non_mersenne_of_odd_prime_dvd isPrime_3 (by decide) (decide_eq_true_eq.mp (List.mem_filter.mp hp₁Q).2).2⟩
            · exact ⟨hp₂P, non_mersenne_of_odd_prime_dvd isPrime_3 (by decide) (decide_eq_true_eq.mp (List.mem_filter.mp hp₂Q).2).2⟩)
        simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, Nat.mul_one, hF3] at hm
        have h1 := hQ1 p₁ hp₁Q; have h2 := hQ1 p₂ hp₂Q
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h1 h2
        rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl
        · exact absurd rfl hne
        · rw [show (11+1:Nat)=12 from rfl, show (23+1:Nat)=24 from rfl, hF12, hF24] at hm; omega
        · rw [show (11+1:Nat)=12 from rfl, show (47+1:Nat)=48 from rfl, hF12, hF48] at hm; omega
        · rw [show (23+1:Nat)=24 from rfl, show (11+1:Nat)=12 from rfl, hF24, hF12] at hm; omega
        · exact absurd rfl hne
        · rw [show (23+1:Nat)=24 from rfl, show (47+1:Nat)=48 from rfl, hF24, hF48] at hm; omega
        · rw [show (47+1:Nat)=48 from rfl, show (11+1:Nat)=12 from rfl, hF48, hF12] at hm; omega
        · rw [show (47+1:Nat)=48 from rfl, show (23+1:Nat)=24 from rfl, hF48, hF24] at hm; omega
        · exact absurd rfl hne
  have h5P : 5 ∈ P := (List.mem_filter.mp h5Q).1
  have hp₂_ex : ∃ p₂ ∈ Q, p₂ = 11 ∨ p₂ = 23 ∨ p₂ = 47 := by
    have hperm := List.perm_cons_erase h5Q
    have hlen := hperm.length_eq
    have hlen_e : 1 ≤ (Q.erase 5).length := by simp at hlen; omega
    cases he : Q.erase 5 with
    | nil => rw [he] at hlen_e; simp at hlen_e
    | cons p₂ rest =>
      have hp₂e : p₂ ∈ Q.erase 5 := by rw [he]; simp
      have hp₂Q : p₂ ∈ Q := hperm.symm.subset (by simp [hp₂e])
      have hne5 : p₂ ≠ 5 := by
        have hnd' := (List.Perm.nodup_iff hperm).mp hQ_nd
        intro heq; subst heq; exact (List.nodup_cons.mp hnd').1 hp₂e
      have hmem := hQ_sub p₂ hp₂Q
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl
      · exact absurd rfl hne5
      · exact ⟨11, hp₂Q, Or.inl rfl⟩
      · exact ⟨23, hp₂Q, Or.inr (Or.inl rfl)⟩
      · exact ⟨47, hp₂Q, Or.inr (Or.inr rfl)⟩
  rcases hp₂_ex with ⟨p₂, hp₂Q, hp₂_val⟩
  have hp₂P : p₂ ∈ P := (List.mem_filter.mp hp₂Q).1
  have hp₂_nm : isMersenneBool p₂ = false :=
    non_mersenne_of_odd_prime_dvd isPrime_3 (by decide) (decide_eq_true_eq.mp (List.mem_filter.mp hp₂Q).2).2
  have hp₂_cap : 5 * F (p₂ + 1) ≤ 4 * (p₂ - 1) := by
    rcases hp₂_val with rfl | rfl | rfl
    · rw [show (11+1:Nat)=12 from rfl, hF12]; omega
    · rw [show (23+1:Nat)=24 from rfl, hF24]; omega
    · rw [show (47+1:Nat)=48 from rfl, hF48]; omega
  -- Step 6: Split on a % 4 (since a is even, a % 4 = 2 or a % 4 = 0).
  by_cases ha4 : a % 4 = 2
  · by_cases ha_eq2 : a = 2
    · subst ha_eq2
      have h2dvd := two_pow_dvd_prod_add_one P hP
      have hrew : (P.map (· + 1)).prod * 5 = 12 * P.prod := by
        have h : 5 * (P.map (· + 1)).prod = 3 * 4 * P.prod := by simpa using heq
        rw [Nat.mul_comm]; exact h
      have h4dvd : 2 ^ P.length ∣ 4 := by
        have h5 : 5 * (P.map (· + 1)).prod = 4 * (3 * P.prod) := by
          calc 5 * (P.map (· + 1)).prod = (P.map (· + 1)).prod * 5 := Nat.mul_comm _ _
            _ = 12 * P.prod := hrew
            _ = 4 * (3 * P.prod) := by rw [show (12:Nat)=4*3 from rfl, Nat.mul_assoc]
        have h2d_5 : 2 ^ P.length ∣ 5 * (P.map (· + 1)).prod := Nat.dvd_trans h2dvd (Nat.dvd_mul_left _ 5)
        have hodd_3P : (3 * P.prod) % 2 = 1 := by
          rw [Nat.mul_mod, odd_prod_of_odd P hP]
        exact two_pow_cancel_odd hodd_3P (h5 ▸ h2d_5)
      have hlen_le : P.length ≤ 2 := by
        have hle : 2 ^ P.length ≤ 4 := Nat.le_of_dvd (by omega) h4dvd
        by_cases hgt : 3 ≤ P.length
        · have : 8 ≤ 2 ^ P.length := by
            calc 8 = 2 ^ 3 := by decide
              _ ≤ 2 ^ P.length := Nat.pow_le_pow_right (by omega) hgt
          omega
        · omega
      have hperm1 := List.perm_cons_erase h3P
      have h5e : 5 ∈ P.erase 3 := by
        cases List.mem_cons.mp (hperm1.subset h5P) with
        | inl h => omega
        | inr h => exact h
      have hperm2 := hperm1.trans (List.Perm.cons 3 (List.perm_cons_erase h5e))
      have hlen2 := hperm2.length_eq
      have hrest_nil : (P.erase 3).erase 5 = [] := by
        cases h : (P.erase 3).erase 5 with
        | nil => rfl
        | cons _ _ => rw [h] at hlen2; simp at hlen2; omega
      rw [hrest_nil] at hperm2
      have hprod1 := perm_prod_eq hperm2
      have hprod2 := perm_prod_eq (hperm2.map (· + 1))
      rw [hprod1, hprod2] at hrew
      simp at hrew
    · have ha6 : 6 ≤ a := by omega
      have h5dvd : 5 ∣ 2 ^ a + 1 := five_dvd_two_pow_two_mod4_add_one ha4
      have hgt5 : 5 < 2 ^ a + 1 := by
        have : 64 ≤ 2 ^ a := by
          calc 64 = 2 ^ 6 := by decide
            _ ≤ 2 ^ a := Nat.pow_le_pow_right (by omega) ha6
        omega
      have hdrop := F_odd_dvd_drop_sharp isPrime_5 (by decide) h5dvd hgt5 h2a_odd
      have hdrop' : 5 * F (2 ^ a + 1) ≤ 4 * 2 ^ a := by omega
      have hm := unitary_master_ineq_subset ha (by omega) hndP hP heq (nodup_singleton p₂)
        (fun x hx => by simp at hx; subst hx; exact ⟨hp₂P, hp₂_nm⟩)
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, Nat.mul_one, hF3] at hm
      have hmul : (2 ^ a * (p₂ - 1)) * (1250 * 2 * 25) < (2 ^ a * (p₂ - 1)) * (3613 * 16) := by
        calc (2 ^ a * (p₂ - 1)) * (1250 * 2 * 25)
            = 25 * (1250 * 2 * 2 ^ a * (p₂ - 1)) := by simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
          _ < 25 * (3613 * F (2 ^ a + 1) * F (p₂ + 1)) := Nat.mul_lt_mul_of_pos_left hm (by omega)
          _ = 3613 * ((5 * F (2 ^ a + 1)) * (5 * F (p₂ + 1))) := by simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
          _ ≤ 3613 * ((4 * 2 ^ a) * (4 * (p₂ - 1))) :=
              Nat.mul_le_mul_left 3613 (Nat.mul_le_mul hdrop' hp₂_cap)
          _ = (2 ^ a * (p₂ - 1)) * (3613 * 16) := by simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      have := Nat.lt_of_mul_lt_mul_left hmul; omega
  · have ha0 : a % 4 = 0 := by omega
    have hnot5_2a : ¬ 5 ∣ 2 ^ a + 1 := lockout_unitary_5 ha0
    have hnot11_2a : ¬ 11 ∣ 2 ^ a + 1 := lockout_unitary_11 ha_even
    have h5rhs : 5 ∣ (2 ^ a + 1) * (P.map (· + 1)).prod := by
      rw [heq]; rcases list_prod_dvd_of_mem h5P with ⟨c, hc⟩
      exact ⟨3 * 2 ^ a * c, by rw [hc]; simp only [Nat.mul_assoc, Nat.mul_left_comm]⟩
    have h5prod : 5 ∣ (P.map (· + 1)).prod := dvd_mul_cancel_prime_left isPrime_5 hnot5_2a h5rhs
    rcases isPrime_5.dvd_prod h5prod with ⟨y5, hy5, h5q⟩
    rcases List.mem_map.mp hy5 with ⟨q, hqP, rfl⟩
    have hq_pr := (hP q hqP).1
    have hq_odd := (hP q hqP).2
    have hq_nm : isMersenneBool q = false := non_mersenne_of_odd_prime_dvd isPrime_5 (by decide) h5q
    have hq_cap : 9 * F (q + 1) ≤ 8 * (q - 1) := cap_5 hq_pr hq_odd h5q
    have hq_ne_p₂ : q ≠ p₂ := by
      intro heq'; subst heq'
      rcases hp₂_val with rfl | rfl | rfl <;> omega
    rcases hp₂_val with rfl | rfl | rfl
    · have h11rhs : 11 ∣ (2 ^ a + 1) * (P.map (· + 1)).prod := by
        rw [heq]; rcases list_prod_dvd_of_mem hp₂P with ⟨c, hc⟩
        exact ⟨3 * 2 ^ a * c, by rw [hc]; simp only [Nat.mul_assoc, Nat.mul_left_comm]⟩
      have h11prod : 11 ∣ (P.map (· + 1)).prod := dvd_mul_cancel_prime_left isPrime_11 hnot11_2a h11rhs
      rcases isPrime_11.dvd_prod h11prod with ⟨y11, hy11, h11r⟩
      rcases List.mem_map.mp hy11 with ⟨r, hrP, rfl⟩
      have hr_pr := (hP r hrP).1
      have hr_odd := (hP r hrP).2
      have hr_nm : isMersenneBool r = false := non_mersenne_of_odd_prime_dvd isPrime_11 (by decide) h11r
      have hr_ne_11 : r ≠ 11 := by intro heq'; subst heq'; omega
      by_cases hrq : r = q
      · subst r
        have hq109 : 109 ≤ q := by
          have h2 : 2 ∣ q + 1 := by omega
          have h110 : 110 ∣ q + 1 := by
            rcases h5q with ⟨c, hc⟩
            have hc11 : 11 ∣ c := dvd_mul_cancel_prime_left isPrime_11 (by decide) (hc ▸ h11r)
            rcases hc11 with ⟨d, rfl⟩
            have hd2 : 2 ∣ d := by
              have : 2 ∣ 55 * d := by omega
              rcases isPrime_two.dvd_mul this with h | h
              · omega
              · exact h
            rcases hd2 with ⟨e, rfl⟩; exact ⟨e, by omega⟩
          have := Nat.le_of_dvd (by omega) h110; omega
        have hm := unitary_master_ineq_simple (S := [11, q]) ha (by omega) hndP hP heq
          (List.nodup_cons.mpr ⟨by simp only [List.mem_cons, List.not_mem_nil, or_false]; exact hq_ne_p₂.symm, nodup_singleton q⟩)
          (fun x hx => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl
            · exact ⟨hp₂P, hp₂_nm⟩
            · exact ⟨hqP, hq_nm⟩)
        simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, Nat.mul_one, hF3] at hm
        exact arith_u_110_q hq109 h5q h11r hm
      · have hr_cap : 21 * F (r + 1) ≤ 20 * (r - 1) := cap_11 hr_pr hr_odd h11r
        have hm := unitary_master_ineq_simple (S := [11, q, r]) ha (by omega) hndP hP heq
          (List.nodup_cons.mpr ⟨by
              intro hmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
              rcases hmem with h | h
              · exact hq_ne_p₂.symm h
              · exact hr_ne_11.symm h,
            List.nodup_cons.mpr ⟨by
              intro hmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
              exact hrq hmem.symm, nodup_singleton r⟩⟩)
          (fun x hx => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl
            · exact ⟨hp₂P, hp₂_nm⟩
            · exact ⟨hqP, hq_nm⟩
            · exact ⟨hrP, hr_nm⟩)
        simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, Nat.mul_one, hF3] at hm
        have hmul : (10 * (q - 1) * (r - 1)) * (1250 * 2 * (5 * 9 * 21)) <
            (10 * (q - 1) * (r - 1)) * (3613 * (4 * 8 * 20)) := by
          calc (10 * (q - 1) * (r - 1)) * (1250 * 2 * (5 * 9 * 21))
              = (5 * 9 * 21) * (1250 * 2 * (10 * ((q - 1) * (r - 1)))) := by simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
            _ < (5 * 9 * 21) * (3613 * (F (11 + 1) * (F (q + 1) * F (r + 1)))) :=
                Nat.mul_lt_mul_of_pos_left hm (by omega)
            _ = 3613 * ((5 * F (11 + 1)) * (9 * F (q + 1)) * (21 * F (r + 1))) := by
                simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
            _ ≤ 3613 * ((4 * 10) * (8 * (q - 1)) * (20 * (r - 1))) :=
                Nat.mul_le_mul_left 3613 (Nat.mul_le_mul (Nat.mul_le_mul hp₂_cap hq_cap) hr_cap)
            _ = (10 * (q - 1) * (r - 1)) * (3613 * (4 * 8 * 20)) := by
                simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
        have := Nat.lt_of_mul_lt_mul_left hmul; omega
    · have hm := unitary_master_ineq_simple (S := [23, q]) ha (by omega) hndP hP heq
        (List.nodup_cons.mpr ⟨by simp only [List.mem_cons, List.not_mem_nil, or_false]; exact hq_ne_p₂.symm, nodup_singleton q⟩)
        (fun x hx => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · exact ⟨hp₂P, hp₂_nm⟩
          · exact ⟨hqP, hq_nm⟩)
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, Nat.mul_one, hF3] at hm
      rw [show (23+1:Nat)=24 from rfl, hF24] at hm
      have hmul : (q - 1) * (9 * 1250 * 2 * 22) < (q - 1) * (3613 * 16 * 8) := by
        calc (q - 1) * (9 * 1250 * 2 * 22)
            = 9 * (1250 * 2 * (22 * (q - 1))) := by simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
          _ < 9 * (3613 * (16 * F (q + 1))) := Nat.mul_lt_mul_of_pos_left hm (by omega)
          _ = 3613 * 16 * (9 * F (q + 1)) := by simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
          _ ≤ 3613 * 16 * (8 * (q - 1)) := Nat.mul_le_mul_left _ hq_cap
          _ = (q - 1) * (3613 * 16 * 8) := by simp only [Nat.mul_assoc, Nat.mul_comm]
      have := Nat.lt_of_mul_lt_mul_left hmul; omega
    · have hm := unitary_master_ineq_simple (S := [47, q]) ha (by omega) hndP hP heq
        (List.nodup_cons.mpr ⟨by simp only [List.mem_cons, List.not_mem_nil, or_false]; exact hq_ne_p₂.symm, nodup_singleton q⟩)
        (fun x hx => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · exact ⟨hp₂P, hp₂_nm⟩
          · exact ⟨hqP, hq_nm⟩)
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, Nat.mul_one, hF3] at hm
      rw [show (47+1:Nat)=48 from rfl, hF48] at hm
      have hmul : (q - 1) * (9 * 1250 * 2 * 46) < (q - 1) * (3613 * 32 * 8) := by
        calc (q - 1) * (9 * 1250 * 2 * 46)
            = 9 * (1250 * 2 * (46 * (q - 1))) := by simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
          _ < 9 * (3613 * (32 * F (q + 1))) := Nat.mul_lt_mul_of_pos_left hm (by omega)
          _ = 3613 * 32 * (9 * F (q + 1)) := by simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
          _ ≤ 3613 * 32 * (8 * (q - 1)) := Nat.mul_le_mul_left _ hq_cap
          _ = (q - 1) * (3613 * 32 * 8) := by simp only [Nat.mul_assoc, Nat.mul_comm]
      have := Nat.lt_of_mul_lt_mul_left hmul; omega

/-! ## Section 7: Main Theorems and Sharpness Witnesses -/

/-- **Main Theorem:** Every flat unitary multiperfect number `n = 2^a * m`
    (`m >= 1` odd and squarefree, `sigma*(n) = k * n`) satisfies `k <= 2`. -/
theorem flat_unitary_abundancy_le_two (n k : Nat) (h : IsFlatUnitaryMultiperfect n k) : k ≤ 2 := by
  rcases h with ⟨a, m, hm1, hmodd, hmsf, rfl, hsig⟩
  have hn_pos : 0 < 2 ^ a * m := Nat.mul_pos (Nat.pow_pos (by omega)) hm1
  have hsig_pos : 0 < sigmaStar (2 ^ a * m) := by
    have h1_mem : 1 ∈ unitaryDivisors (2 ^ a * m) :=
      (mem_unitaryDivisors hn_pos).mpr ⟨by omega, Nat.one_dvd _, by simp⟩
    unfold sigmaStar
    have := list_sum_ge_one_of_mem h1_mem
    omega
  have hk1 : 1 ≤ k := by
    by_cases hk0 : k = 0
    · subst hk0; simp at hsig; omega
    · omega
  let P := primeFactors m
  have hP_prod : P.prod = m := primeFactors_prod m hm1
  have hP_nd : P.Nodup := nodup_of_squarefree hm1 hmsf
  have hP_odd : ∀ p ∈ P, IsPrime p ∧ p % 2 = 1 := odd_of_primeFactors_odd hm1 hmodd
  by_cases ha0 : a = 0
  · subst ha0
    simp only [Nat.pow_zero, Nat.one_mul] at hsig
    have hs := sigmaStar_flat_zero P hP_nd hP_odd
    rw [hP_prod] at hs
    have heq : (P.map (· + 1)).prod = k * P.prod := by rw [← hs, hsig, hP_prod]
    have ⟨hk_eq, _⟩ := a_zero_forces_one hk1 hP_odd heq
    omega
  · have ha1 : 1 ≤ a := by omega
    have heq : (2 ^ a + 1) * (P.map (· + 1)).prod = k * 2 ^ a * P.prod := by
      have hs := sigmaStar_flat_pos ha1 P hP_nd hP_odd
      rw [hP_prod] at hs ⊢
      rw [← hs, hsig, Nat.mul_assoc]
    have hbound := unitary_master_ineq_simple ha1 hk1 hP_nd hP_odd heq List.nodup_nil (fun _ h => by cases h)
    simp only [List.map_nil, List.prod_nil, Nat.mul_one] at hbound
    have hFk_le2 : F k ≤ 2 := by omega
    rcases k_values_of_F_le_2 hk1 hFk_le2 with hle2 | rfl
    · exact hle2
    · exact absurd heq (fun h => not_k_eq_3 ha1 hP_nd hP_odd h)

/-- Corollary: The only flat unitary `1`-perfect number is `n = 1`. -/
theorem flat_unitary_k_eq_one (n : Nat) (h : IsFlatUnitaryMultiperfect n 1) : n = 1 := by
  rcases h with ⟨a, m, hm1, hmodd, hmsf, rfl, hsig⟩
  let P := primeFactors m
  have hP_prod : P.prod = m := primeFactors_prod m hm1
  have hP_nd : P.Nodup := nodup_of_squarefree hm1 hmsf
  have hP_odd : ∀ p ∈ P, IsPrime p ∧ p % 2 = 1 := odd_of_primeFactors_odd hm1 hmodd
  by_cases ha0 : a = 0
  · subst ha0
    simp only [Nat.pow_zero, Nat.one_mul] at hsig ⊢
    have hs := sigmaStar_flat_zero P hP_nd hP_odd
    rw [hP_prod] at hs
    have heq : (P.map (· + 1)).prod = 1 * P.prod := by rw [← hs, hsig, hP_prod, Nat.one_mul]
    have ⟨_, hnil⟩ := a_zero_forces_one (by omega) hP_odd heq
    rw [← hP_prod, hnil]; rfl
  · exfalso
    have ha1 : 1 ≤ a := by omega
    have hs := sigmaStar_flat_pos ha1 P hP_nd hP_odd
    rw [hP_prod] at hs
    have hprod_le : P.prod ≤ (P.map (· + 1)).prod := by
      have : ∀ L : List Nat, L.prod ≤ (L.map (· + 1)).prod := by
        intro L; induction L with
        | nil => simp
        | cons x t ih => simp only [List.prod_cons, List.map_cons]; exact Nat.mul_le_mul (by omega) ih
      exact this P
    rw [hP_prod] at hprod_le
    have hlt : 2 ^ a * m < (2 ^ a + 1) * (P.map (· + 1)).prod := by
      calc 2 ^ a * m < (2 ^ a + 1) * m := Nat.mul_lt_mul_of_pos_right (by omega) hm1
        _ ≤ (2 ^ a + 1) * (P.map (· + 1)).prod := Nat.mul_le_mul_left _ hprod_le
    rw [← hs, hsig, Nat.one_mul] at hlt
    omega

/-- Explicit witness 1: `6 = 2 * 3` is a flat unitary `2`-perfect number. -/
theorem flat_unitary_two_perfect_6 : IsFlatUnitaryMultiperfect 6 2 := by
  let P : List Nat := [3]
  have hnd : P.Nodup := by decide
  have hP : ∀ p ∈ P, IsPrime p ∧ p % 2 = 1 := by
    intro p hp; simp only [P, List.mem_cons, List.not_mem_nil, or_false] at hp
    subst hp; exact ⟨isPrime_3, by decide⟩
  refine ⟨1, P.prod, by decide, by decide,
          squarefree_of_nodup_primes hnd (fun p hp => (hP p hp).1), by decide, ?_⟩
  rw [show (6 : Nat) = 2 ^ 1 * P.prod by decide, sigmaStar_flat_pos (by decide) P hnd hP]; decide

/-- Explicit witness 2: `60 = 2^2 * 3 * 5` is a flat unitary `2`-perfect number. -/
theorem flat_unitary_two_perfect_60 : IsFlatUnitaryMultiperfect 60 2 := by
  let P : List Nat := [3, 5]
  have hnd : P.Nodup := by decide
  have hP : ∀ p ∈ P, IsPrime p ∧ p % 2 = 1 := by
    intro p hp; simp only [P, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨isPrime_3, by decide⟩
    · exact ⟨isPrime_5, by decide⟩
  refine ⟨2, P.prod, by decide, by decide,
          squarefree_of_nodup_primes hnd (fun p hp => (hP p hp).1), by decide, ?_⟩
  rw [show (60 : Nat) = 2 ^ 2 * P.prod by decide, sigmaStar_flat_pos (by decide) P hnd hP]; decide

/-- Explicit witness 3: `87360 = 2^6 * 3 * 5 * 7 * 13` is a flat unitary `2`-perfect number. -/
theorem flat_unitary_two_perfect_87360 : IsFlatUnitaryMultiperfect 87360 2 := by
  let P : List Nat := [3, 5, 7, 13]
  have hnd : P.Nodup := by decide
  have hP : ∀ p ∈ P, IsPrime p ∧ p % 2 = 1 := by
    intro p hp; simp only [P, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨isPrime_3, by decide⟩
    · exact ⟨isPrime_5, by decide⟩
    · exact ⟨isPrime_7, by decide⟩
    · exact ⟨isPrime_13, by decide⟩
  refine ⟨6, P.prod, by decide, by decide,
          squarefree_of_nodup_primes hnd (fun p hp => (hP p hp).1), by decide, ?_⟩
  rw [show (87360 : Nat) = 2 ^ 6 * P.prod by decide, sigmaStar_flat_pos (by decide) P hnd hP]; decide

/-- The bound `k <= 2` is sharp. -/
theorem flat_unitary_abundancy_sharp : ∃ n : Nat, IsFlatUnitaryMultiperfect n 2 :=
  ⟨87360, flat_unitary_two_perfect_87360⟩

end FlatUnitaryMultiperfect

#print axioms FlatUnitaryMultiperfect.flat_unitary_abundancy_le_two
#print axioms FlatUnitaryMultiperfect.flat_unitary_k_eq_one
#print axioms FlatUnitaryMultiperfect.flat_unitary_two_perfect_6
#print axioms FlatUnitaryMultiperfect.flat_unitary_two_perfect_60
#print axioms FlatUnitaryMultiperfect.flat_unitary_two_perfect_87360
#print axioms FlatUnitaryMultiperfect.flat_unitary_abundancy_sharp
