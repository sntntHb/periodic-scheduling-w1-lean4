/-
  FORM-20504: Complete Resolution of Henning Fernau's Periodic Scheduling
  Open Problems from Dagstuhl Seminar 09511
  (DagSemProc.09511.3, pp. 9-10, DOI 10.4230/DagSemProc.09511.3)

  Pure standalone Lean 4 (v4.36.0, Init-only, zero external imports, complete proof).
-/

namespace PeriodicScheduling

-- ============================================================================
-- Section 1: Verbatim Problem Definitions
-- ============================================================================

/-- Two periodic customers (s₁, p₁) and (s₂, p₂) do not collide on non-negative days. -/
def PeriodicDisjoint (s₁ : Int) (p₁ : Nat) (s₂ : Int) (p₂ : Nat) : Prop :=
  ∀ x y : Nat, s₁ + (x : Int) * (p₁ : Int) ≠ s₂ + (y : Int) * (p₂ : Int)

/-- Two periodic customers (s₁, p₁) and (s₂, p₂) do not collide on integer days. -/
def PeriodicDisjointInt (s₁ : Int) (p₁ : Nat) (s₂ : Int) (p₂ : Nat) : Prop :=
  ∀ x y : Int, s₁ + x * (p₁ : Int) ≠ s₂ + y * (p₂ : Int)

/-- Fernau Version 1: Maximize the number of happy customers served by one car. -/
def Version1Yes (n : Nat) (p : Fin n → Nat) (k : Nat) : Prop :=
  ∃ (idx : Fin k → Fin n) (s : Fin k → Int),
    (∀ a b : Fin k, idx a = idx b → a = b) ∧
    (∀ a b : Fin k, a ≠ b → PeriodicDisjoint (s a) (p (idx a)) (s b) (p (idx b)))

/-- Fernau Version 3 (with given start days s): Partition all n customers into k' cars. -/
def Version3GivenYes (n : Nat) (p : Fin n → Nat) (s : Fin n → Int) (k' : Nat) : Prop :=
  ∃ car : Fin n → Fin k',
    ∀ i j : Fin n, i ≠ j → car i = car j → PeriodicDisjoint (s i) (p i) (s j) (p j)

/-- Fernau Version 3 (without given start days): Choose start days and k' cars for all n customers. -/
def Version3FreeYes (n : Nat) (p : Fin n → Nat) (k' : Nat) : Prop :=
  ∃ (s : Fin n → Int) (car : Fin n → Fin k'),
    ∀ i j : Fin n, i ≠ j → car i = car j → PeriodicDisjoint (s i) (p i) (s j) (p j)

/-- Simple undirected graph on Fin n. -/
structure SimpleGraph (n : Nat) where
  adj : Fin n → Fin n → Prop
  symm : ∀ u v, adj u v → adj v u
  loopless : ∀ u, ¬ adj u u

/-- k-Clique in an arbitrary graph (V, adj). -/
def HasKClique (V : Type) (adj : V → V → Prop) (k : Nat) : Prop :=
  ∃ f : Fin k → V, ∀ a b : Fin k, a ≠ b → adj (f a) (f b)

/-- k-Independent Set in a simple graph on Fin n. -/
def HasKIndepSet (n : Nat) (G : SimpleGraph n) (k : Nat) : Prop :=
  ∃ f : Fin k → Fin n,
    (∀ a b : Fin k, f a = f b → a = b) ∧
    (∀ a b : Fin k, a ≠ b → ¬ G.adj (f a) (f b))

/-- Proper c-Coloring of a simple graph on Fin n. -/
def IsKColorable (n : Nat) (G : SimpleGraph n) (c : Nat) : Prop :=
  ∃ col : Fin n → Fin c, ∀ u v : Fin n, G.adj u v → col u ≠ col v

-- ============================================================================
-- Section 2: Elementary Number Theory Toolkit (Init-only)
-- ============================================================================

def IsPrime (q : Nat) : Prop :=
  q ≥ 2 ∧ ∀ d : Nat, d ∣ q → d = 1 ∨ d = q

/-- Extended Euclidean algorithm returning (x, y) with gcd a b = x * a + y * b. -/
def bezoutPair : Nat → Nat → Int × Int
  | 0, _ => (0, 1)
  | a + 1, b =>
    let (x, y) := bezoutPair (b % (a + 1)) (a + 1)
    (y - ((b / (a + 1) : Nat) : Int) * x, x)
termination_by a _ => a
decreasing_by
  exact Nat.mod_lt b (Nat.succ_pos a)

theorem bezoutPair_spec : ∀ a b : Nat,
    ((Nat.gcd a b : Nat) : Int) =
      (bezoutPair a b).1 * (a : Int) + (bezoutPair a b).2 * (b : Int) := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro b
    cases a with
    | zero =>
      simp [bezoutPair]
    | succ a =>
      rw [bezoutPair]
      simp only
      rw [Nat.gcd_rec (a + 1) b]
      rw [ih (b % (a + 1)) (Nat.mod_lt b (Nat.succ_pos a)) (a + 1)]
      have hdiv : ((b % (a + 1) : Nat) : Int) =
          (b : Int) - ((b / (a + 1) : Nat) : Int) * ((a + 1 : Nat) : Int) := by
        have h : (a + 1) * (b / (a + 1)) + b % (a + 1) = b := Nat.div_add_mod b (a + 1)
        have h' : (((a + 1) * (b / (a + 1)) + b % (a + 1) : Nat) : Int) = (b : Int) :=
          congrArg (fun t : Nat => (t : Int)) h
        rw [Int.natCast_add, Int.natCast_mul, Int.mul_comm] at h'
        omega
      rw [hdiv]
      generalize (bezoutPair (b % (a + 1)) (a + 1)).1 = h1
      generalize (bezoutPair (b % (a + 1)) (a + 1)).2 = h2
      calc
        h1 * ((b : Int) - ((b / (a + 1) : Nat) : Int) * ((a + 1 : Nat) : Int)) +
            h2 * ((a + 1 : Nat) : Int)
          = h1 * (b : Int) - h1 * (((b / (a + 1) : Nat) : Int) * ((a + 1 : Nat) : Int)) +
              h2 * ((a + 1 : Nat) : Int) := by rw [Int.mul_sub]
        _ = h1 * (b : Int) - ((b / (a + 1) : Nat) : Int) * h1 * ((a + 1 : Nat) : Int) +
              h2 * ((a + 1 : Nat) : Int) := by
              rw [← Int.mul_assoc, Int.mul_comm h1 ((b / (a + 1) : Nat) : Int)]
        _ = (h2 - ((b / (a + 1) : Nat) : Int) * h1) * ((a + 1 : Nat) : Int) +
              h1 * (b : Int) := by
              rw [Int.sub_mul]
              omega

theorem bezout (a b : Nat) :
    ∃ x y : Int, ((Nat.gcd a b : Nat) : Int) = x * (a : Int) + y * (b : Int) :=
  ⟨(bezoutPair a b).1, (bezoutPair a b).2, bezoutPair_spec a b⟩

/-- Collision characterization: PeriodicDisjoint ↔ PeriodicDisjointInt ↔ ¬ gcd(p₁, p₂) ∣ (s₁ - s₂). -/
theorem periodicDisjointInt_iff_not_gcd_dvd (s₁ : Int) (p₁ : Nat) (s₂ : Int) (p₂ : Nat) :
    PeriodicDisjointInt s₁ p₁ s₂ p₂ ↔ ¬ (((Nat.gcd p₁ p₂ : Nat) : Int) ∣ (s₁ - s₂)) := by
  constructor
  · intro h hdvd
    rcases hdvd with ⟨k, hk⟩
    rcases bezout p₁ p₂ with ⟨x, y, hxy⟩
    have h1 : s₁ - s₂ = (x * k) * (p₁ : Int) + (y * k) * (p₂ : Int) := by
      have ha : x * (p₁ : Int) * k = (x * k) * (p₁ : Int) := by
        rw [Int.mul_assoc, Int.mul_comm (p₁ : Int) k, ← Int.mul_assoc]
      have hb : y * (p₂ : Int) * k = (y * k) * (p₂ : Int) := by
        rw [Int.mul_assoc, Int.mul_comm (p₂ : Int) k, ← Int.mul_assoc]
      calc s₁ - s₂ = ((Nat.gcd p₁ p₂ : Nat) : Int) * k := hk
        _ = (x * (p₁ : Int) + y * (p₂ : Int)) * k := by rw [hxy]
        _ = x * (p₁ : Int) * k + y * (p₂ : Int) * k := by rw [Int.add_mul]
        _ = (x * k) * (p₁ : Int) + (y * k) * (p₂ : Int) := by rw [ha, hb]
    have hcol : s₁ + (-(x * k)) * (p₁ : Int) = s₂ + (y * k) * (p₂ : Int) := by
      rw [Int.neg_mul]
      omega
    exact h (-(x * k)) (y * k) hcol
  · intro hnot x y hxy
    apply hnot
    have hg1 : ((Nat.gcd p₁ p₂ : Nat) : Int) ∣ (p₁ : Int) :=
      Int.ofNat_dvd.mpr (Nat.gcd_dvd_left p₁ p₂)
    have hg2 : ((Nat.gcd p₁ p₂ : Nat) : Int) ∣ (p₂ : Int) :=
      Int.ofNat_dvd.mpr (Nat.gcd_dvd_right p₁ p₂)
    rcases hg1 with ⟨c₁, hc₁⟩
    rcases hg2 with ⟨c₂, hc₂⟩
    refine ⟨y * c₂ - x * c₁, ?_⟩
    have hdiff : s₁ - s₂ = y * (p₂ : Int) - x * (p₁ : Int) := by omega
    rw [hdiff, hc₁, hc₂, Int.mul_sub]
    have ha : ((Nat.gcd p₁ p₂ : Nat) : Int) * (y * c₂) = y * (((Nat.gcd p₁ p₂ : Nat) : Int) * c₂) := by
      rw [← Int.mul_assoc, Int.mul_comm ((Nat.gcd p₁ p₂ : Nat) : Int) y, Int.mul_assoc]
    have hb : ((Nat.gcd p₁ p₂ : Nat) : Int) * (x * c₁) = x * (((Nat.gcd p₁ p₂ : Nat) : Int) * c₁) := by
      rw [← Int.mul_assoc, Int.mul_comm ((Nat.gcd p₁ p₂ : Nat) : Int) x, Int.mul_assoc]
    omega

theorem periodicDisjoint_iff_periodicDisjointInt (s₁ : Int) (p₁ : Nat) (s₂ : Int) (p₂ : Nat)
    (hp₁ : p₁ > 0) (hp₂ : p₂ > 0) :
    PeriodicDisjoint s₁ p₁ s₂ p₂ ↔ PeriodicDisjointInt s₁ p₁ s₂ p₂ := by
  constructor
  · intro h x y hxy
    let m : Nat := x.natAbs + y.natAbs
    have hx_nonneg : 0 ≤ x + (m : Int) * (p₂ : Int) := by
      have hm : (m : Int) ≥ x.natAbs := by omega
      have hp2_ge1 : (p₂ : Int) ≥ 1 := by omega
      have hmul : (m : Int) * (p₂ : Int) ≥ (m : Int) * 1 :=
        Int.mul_le_mul_of_nonneg_left hp2_ge1 (by omega)
      omega
    have hy_nonneg : 0 ≤ y + (m : Int) * (p₁ : Int) := by
      have hm : (m : Int) ≥ y.natAbs := by omega
      have hp1_ge1 : (p₁ : Int) ≥ 1 := by omega
      have hmul : (m : Int) * (p₁ : Int) ≥ (m : Int) * 1 :=
        Int.mul_le_mul_of_nonneg_left hp1_ge1 (by omega)
      omega
    let xn : Nat := (x + (m : Int) * (p₂ : Int)).toNat
    let yn : Nat := (y + (m : Int) * (p₁ : Int)).toNat
    have hxn : (xn : Int) = x + (m : Int) * (p₂ : Int) := Int.toNat_of_nonneg hx_nonneg
    have hyn : (yn : Int) = y + (m : Int) * (p₁ : Int) := Int.toNat_of_nonneg hy_nonneg
    apply h xn yn
    rw [hxn, hyn, Int.add_mul, Int.add_mul]
    have hcomm : (m : Int) * (p₂ : Int) * (p₁ : Int) = (m : Int) * (p₁ : Int) * (p₂ : Int) := by
      rw [Int.mul_assoc, Int.mul_comm (p₂ : Int) (p₁ : Int), ← Int.mul_assoc]
    omega
  · intro h x y
    exact h (x : Int) (y : Int)

theorem periodicDisjoint_iff_not_gcd_dvd (s₁ : Int) (p₁ : Nat) (s₂ : Int) (p₂ : Nat)
    (hp₁ : p₁ > 0) (hp₂ : p₂ > 0) :
    PeriodicDisjoint s₁ p₁ s₂ p₂ ↔ ¬ (((Nat.gcd p₁ p₂ : Nat) : Int) ∣ (s₁ - s₂)) :=
  (periodicDisjoint_iff_periodicDisjointInt s₁ p₁ s₂ p₂ hp₁ hp₂).trans
    (periodicDisjointInt_iff_not_gcd_dvd s₁ p₁ s₂ p₂)

-- ============================================================================
-- Section 3: Coprimality, Primes, and Chinese Remainder Theorem
-- ============================================================================

theorem coprime_dvd_of_dvd_mul_left {a b c : Nat} (hcop : Nat.gcd a b = 1) (hd : a ∣ b * c) :
    a ∣ c := by
  rcases bezout a b with ⟨x, y, hxy⟩
  rw [hcop] at hxy
  rcases hd with ⟨k, hk⟩
  have hc : (c : Int) = (a : Int) * (x * (c : Int) + y * (k : Int)) := by
    have h1 : (1 : Int) * (c : Int) = (x * (a : Int) + y * (b : Int)) * (c : Int) := by
      have hxy' : (1 : Int) = x * (a : Int) + y * (b : Int) := hxy
      rw [← hxy']
    have h2 : (b : Int) * (c : Int) = (a : Int) * (k : Int) := by
      have := congrArg (fun t : Nat => (t : Int)) hk
      simpa [Int.natCast_mul] using this
    rw [Int.one_mul, Int.add_mul] at h1
    rw [Int.mul_add]
    have hxa : x * (a : Int) * (c : Int) = (a : Int) * (x * (c : Int)) := by
      rw [Int.mul_comm x (a : Int), Int.mul_assoc]
    have hyb : y * (b : Int) * (c : Int) = (a : Int) * (y * (k : Int)) := by
      rw [Int.mul_assoc, h2, ← Int.mul_assoc, Int.mul_comm y (a : Int), Int.mul_assoc]
    omega
  exact Int.ofNat_dvd.mp ⟨x * (c : Int) + y * (k : Int), hc⟩

theorem coprime_mul_right {a b c : Nat} (hab : Nat.gcd a b = 1) (hac : Nat.gcd a c = 1) :
    Nat.gcd a (b * c) = 1 := by
  let g := Nat.gcd a (b * c)
  have hga : g ∣ a := Nat.gcd_dvd_left a (b * c)
  have hgbc : g ∣ b * c := Nat.gcd_dvd_right a (b * c)
  have hgb1 : Nat.gcd g b = 1 := by
    have hd : Nat.gcd g b ∣ Nat.gcd a b :=
      Nat.dvd_gcd (Nat.dvd_trans (Nat.gcd_dvd_left g b) hga) (Nat.gcd_dvd_right g b)
    rw [hab] at hd
    exact Nat.dvd_one.mp hd
  have hgc : g ∣ c := coprime_dvd_of_dvd_mul_left hgb1 hgbc
  have hg1 : g ∣ Nat.gcd a c := Nat.dvd_gcd hga hgc
  rw [hac] at hg1
  exact Nat.dvd_one.mp hg1

theorem coprime_mul_left {a b c : Nat} (hac : Nat.gcd a c = 1) (hbc : Nat.gcd b c = 1) :
    Nat.gcd (a * b) c = 1 := by
  rw [Nat.gcd_comm]
  exact coprime_mul_right (by rw [Nat.gcd_comm]; exact hac) (by rw [Nat.gcd_comm]; exact hbc)

theorem coprime_pow_right {a b : Nat} (hab : Nat.gcd a b = 1) : ∀ e : Nat, Nat.gcd a (b ^ e) = 1
  | 0 => by simp
  | e + 1 => by
    rw [Nat.pow_succ]
    exact coprime_mul_right (coprime_pow_right hab e) hab

theorem coprime_pow_left {a b : Nat} (hab : Nat.gcd a b = 1) (e : Nat) : Nat.gcd (a ^ e) b = 1 := by
  rw [Nat.gcd_comm]
  exact coprime_pow_right (by rw [Nat.gcd_comm]; exact hab) e

theorem prime_coprime_of_not_dvd {q a : Nat} (hq : IsPrime q) (hnd : ¬ (q ∣ a)) :
    Nat.gcd q a = 1 := by
  have hd : Nat.gcd q a ∣ q := Nat.gcd_dvd_left q a
  rcases hq.2 (Nat.gcd q a) hd with h1 | hq'
  · exact h1
  · exfalso
    apply hnd
    rw [← hq']
    exact Nat.gcd_dvd_right q a

theorem prime_dvd_mul {q a b : Nat} (hq : IsPrime q) (hd : q ∣ a * b) :
    q ∣ a ∨ q ∣ b := by
  by_cases ha : q ∣ a
  · exact Or.inl ha
  · exact Or.inr (coprime_dvd_of_dvd_mul_left (prime_coprime_of_not_dvd hq ha) hd)

theorem prime_dvd_pow {q a : Nat} (hq : IsPrime q) : ∀ e : Nat, q ∣ a ^ e → q ∣ a
  | 0, h => by
    have h1 : q = 1 := Nat.dvd_one.mp h
    have := hq.1
    omega
  | e + 1, h => by
    rw [Nat.pow_succ] at h
    rcases prime_dvd_mul hq h with h1 | h2
    · exact prime_dvd_pow hq e h1
    · exact h2

theorem prime_ne_coprime {p q : Nat} (hp : IsPrime p) (hq : IsPrime q) (hne : p ≠ q) :
    Nat.gcd p q = 1 := by
  apply prime_coprime_of_not_dvd hp
  intro hd
  rcases hq.2 p hd with h1 | heq
  · have := hp.1; omega
  · exact hne heq

theorem coprime_mul_dvd {a b : Nat} {x : Int} (hcop : Nat.gcd a b = 1)
    (ha : (a : Int) ∣ x) (hb : (b : Int) ∣ x) : ((a * b : Nat) : Int) ∣ x := by
  rcases bezout a b with ⟨u, v, huv⟩
  rw [hcop] at huv
  rcases ha with ⟨k₁, hk₁⟩
  rcases hb with ⟨k₂, hk₂⟩
  refine ⟨u * k₂ + v * k₁, ?_⟩
  rw [Int.natCast_mul, Int.mul_add]
  have huv' : (1 : Int) = u * (a : Int) + v * (b : Int) := huv
  have h1 : (1 : Int) * x = (u * (a : Int) + v * (b : Int)) * x := by rw [← huv']
  rw [Int.one_mul, Int.add_mul] at h1
  have t1 : u * (a : Int) * x = (a : Int) * (b : Int) * (u * k₂) := by
    rw [hk₂]
    calc u * (a : Int) * ((b : Int) * k₂)
      _ = u * ((a : Int) * (b : Int)) * k₂ := by rw [Int.mul_assoc, Int.mul_assoc, Int.mul_assoc]
      _ = (a : Int) * (b : Int) * u * k₂ := by rw [Int.mul_comm u ((a : Int) * (b : Int))]
      _ = (a : Int) * (b : Int) * (u * k₂) := by rw [Int.mul_assoc]
  have t2 : v * (b : Int) * x = (a : Int) * (b : Int) * (v * k₁) := by
    rw [hk₁]
    calc v * (b : Int) * ((a : Int) * k₁)
      _ = v * ((b : Int) * (a : Int)) * k₁ := by rw [Int.mul_assoc, Int.mul_assoc, Int.mul_assoc]
      _ = v * ((a : Int) * (b : Int)) * k₁ := by rw [Int.mul_comm (b : Int) (a : Int)]
      _ = (a : Int) * (b : Int) * v * k₁ := by rw [Int.mul_comm v ((a : Int) * (b : Int))]
      _ = (a : Int) * (b : Int) * (v * k₁) := by rw [Int.mul_assoc]
  omega

/-- Chinese Remainder Theorem for two coprime moduli. -/
theorem crt_two {m₁ m₂ : Nat} (hcop : Nat.gcd m₁ m₂ = 1) (r₁ r₂ : Int) :
    ∃ x : Int, ((m₁ : Int) ∣ (x - r₁)) ∧ ((m₂ : Int) ∣ (x - r₂)) := by
  rcases bezout m₁ m₂ with ⟨u, v, huv⟩
  rw [hcop] at huv
  refine ⟨r₁ + (m₁ : Int) * (u * (r₂ - r₁)), ?_, ?_⟩
  · refine ⟨u * (r₂ - r₁), ?_⟩
    omega
  · refine ⟨-v * (r₂ - r₁), ?_⟩
    have h1 : (m₁ : Int) * u = 1 - v * (m₂ : Int) := by
      have : u * (m₁ : Int) = (m₁ : Int) * u := Int.mul_comm u (m₁ : Int)
      omega
    have h2 : (m₁ : Int) * (u * (r₂ - r₁)) = (1 - v * (m₂ : Int)) * (r₂ - r₁) := by
      rw [← Int.mul_assoc, h1]
    rw [h2, Int.sub_mul, Int.one_mul]
    have h3 : v * (m₂ : Int) * (r₂ - r₁) = (m₂ : Int) * (v * (r₂ - r₁)) := by
      rw [Int.mul_comm v (m₂ : Int), Int.mul_assoc]
    have h4 : (m₂ : Int) * (-v * (r₂ - r₁)) = -((m₂ : Int) * (v * (r₂ - r₁))) := by
      rw [Int.neg_mul, Int.mul_neg]
    omega

/-- Product of a list of natural numbers. -/
def listProd : List Nat → Nat
  | [] => 1
  | m :: ms => m * listProd ms

theorem coprime_listProd {a : Nat} : ∀ {ms : List Nat},
    (∀ m ∈ ms, Nat.gcd a m = 1) → Nat.gcd a (listProd ms) = 1
  | [], _ => by simp [listProd]
  | m :: ms, h => by
    simp only [listProd]
    apply coprime_mul_right
    · exact h m (List.Mem.head ms)
    · exact coprime_listProd (fun x hx => h x (List.Mem.tail m hx))

theorem dvd_listProd : ∀ {x : Nat} {ms : List Nat}, x ∈ ms → x ∣ listProd ms
  | _, [], h => nomatch h
  | x, m :: ms, h => by
    simp only [listProd]
    cases h with
    | head => exact Nat.dvd_mul_right x (listProd ms)
    | tail _ htl => exact Nat.dvd_trans (dvd_listProd htl) (Nat.dvd_mul_left (listProd ms) m)

/-- Chinese Remainder Theorem for a list of (modulus, residue) pairs with pairwise coprime moduli. -/
theorem crt_list : ∀ (pairs : List (Nat × Int)),
    (∀ (i j : Nat) (hi : i < pairs.length) (hj : j < pairs.length),
      i ≠ j → Nat.gcd (pairs[i].1) (pairs[j].1) = 1) →
    ∃ x : Int, ∀ (i : Nat) (hi : i < pairs.length),
      ((pairs[i].1 : Nat) : Int) ∣ (x - pairs[i].2)
  | [], _ => ⟨0, fun i hi => by simp at hi⟩
  | (m, r) :: rest, hcop => by
    have hrest : ∀ (i j : Nat) (hi : i < rest.length) (hj : j < rest.length),
        i ≠ j → Nat.gcd (rest[i].1) (rest[j].1) = 1 := by
      intro i j hi hj hne
      exact hcop (i + 1) (j + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj) (by omega)
    rcases crt_list rest hrest with ⟨x_rest, hx_rest⟩
    let M := listProd (rest.map Prod.fst)
    have hmM : Nat.gcd m M = 1 := by
      apply coprime_listProd
      intro m' hm'
      rw [List.mem_map] at hm'
      rcases hm' with ⟨⟨m', r'⟩, hmem, rfl⟩
      rcases List.getElem_of_mem hmem with ⟨idx, hidx, heq⟩
      have h := hcop 0 (idx + 1) (by simp) (Nat.succ_lt_succ hidx) (by omega)
      simp only [List.getElem_cons_zero, List.getElem_cons_succ] at h
      rw [heq] at h
      exact h
    rcases crt_two hmM r x_rest with ⟨x, hx1, hx2⟩
    refine ⟨x, ?_⟩
    intro i hi
    cases i with
    | zero =>
      simpa using hx1
    | succ i' =>
      have hi' : i' < rest.length := Nat.lt_of_succ_lt_succ hi
      have hdiv_M : rest[i'].1 ∣ M :=
        dvd_listProd (List.mem_map.mpr ⟨rest[i'], List.getElem_mem hi', rfl⟩)
      have h1 : ((rest[i'].1 : Nat) : Int) ∣ (x - x_rest) :=
        Int.dvd_trans (Int.ofNat_dvd.mpr hdiv_M) hx2
      have h2 : ((rest[i'].1 : Nat) : Int) ∣ (x_rest - rest[i'].2) := hx_rest i' hi'
      have hsum : ((rest[i'].1 : Nat) : Int) ∣ ((x - x_rest) + (x_rest - rest[i'].2)) :=
        Int.dvd_add h1 h2
      have heq : (x - x_rest) + (x_rest - rest[i'].2) = x - rest[i'].2 := by omega
      rw [heq] at hsum
      simpa using hsum

/-- Every natural number n ≥ 2 has a prime divisor. -/
theorem exists_prime_dvd : ∀ n : Nat, n ≥ 2 → ∃ q : Nat, IsPrime q ∧ q ∣ n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases hp : IsPrime n
    · exact ⟨n, hp, Nat.dvd_refl n⟩
    · simp only [IsPrime] at hp
      have hnotall : ¬ (∀ d, d ∣ n → d = 1 ∨ d = n) := fun h => hp ⟨hn, h⟩
      have hex : ∃ d, d ∣ n ∧ d ≠ 1 ∧ d ≠ n := by
        apply Classical.byContradiction
        intro h
        apply hnotall
        intro d hd
        by_cases h1 : d = 1
        · exact Or.inl h1
        · by_cases h2 : d = n
          · exact Or.inr h2
          · exact False.elim (h ⟨d, hd, h1, h2⟩)
      rcases hex with ⟨d, hdn, hd1, hdn_ne⟩
      have hd_pos : d > 0 := by
        rcases hdn with ⟨k, hk⟩
        cases d with
        | zero => simp at hk; omega
        | succ _ => exact Nat.succ_pos _
      have hd_le : d ≤ n := Nat.le_of_dvd (by omega) hdn
      have hd_lt : d < n := Nat.lt_of_le_of_ne hd_le hdn_ne
      have hd_ge2 : d ≥ 2 := by omega
      rcases ih d hd_lt hd_ge2 with ⟨q, hqp, hqd⟩
      exact ⟨q, hqp, Nat.dvd_trans hqd hdn⟩

/-- Factorial function for Euclid's proof of infinitely many primes. -/
def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem fact_pos : ∀ n : Nat, fact n > 0
  | 0 => by simp [fact]
  | n + 1 => Nat.mul_pos (Nat.succ_pos n) (fact_pos n)

theorem dvd_fact : ∀ {k n : Nat}, 1 ≤ k → k ≤ n → k ∣ fact n := by
  intro k n hk hkn
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [fact]
    by_cases h : k = n + 1
    · rw [h]; exact Nat.dvd_mul_right (n + 1) (fact n)
    · exact Nat.dvd_trans (ih (by omega)) (Nat.dvd_mul_left (fact n) (n + 1))

/-- Euclid's theorem: for every N, there exists a prime q > N. -/
theorem exists_prime_gt (N : Nat) : ∃ q : Nat, q > N ∧ IsPrime q := by
  have hge2 : fact N + 1 ≥ 2 := by
    have := fact_pos N
    omega
  rcases exists_prime_dvd (fact N + 1) hge2 with ⟨q, hqp, hqd⟩
  refine ⟨q, ?_, hqp⟩
  apply Classical.byContradiction
  intro hle
  have hqle : q ≤ N := by omega
  have hqge1 : 1 ≤ q := by have := hqp.1; omega
  have hqfact : q ∣ fact N := dvd_fact hqge1 hqle
  have hq1 : q ∣ 1 := (Nat.dvd_add_right hqfact).mp hqd
  have : q = 1 := Nat.dvd_one.mp hq1
  have := hqp.1
  omega

/-- Existence of any finite number m of pairwise distinct primes all strictly greater than B. -/
theorem exists_distinct_primes (B : Nat) : ∀ m : Nat,
    ∃ ps : Fin m → Nat, (∀ i, ps i > B ∧ IsPrime (ps i)) ∧
      (∀ i j, ps i = ps j → i = j)
  | 0 => ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | m + 1 => by
    rcases exists_distinct_primes B m with ⟨ps, hps, hinj⟩
    let bound : Nat := List.foldl max B (List.ofFn ps)
    have hbound_ge_B : bound ≥ B := by
      have haux : ∀ (l : List Nat) (acc : Nat), List.foldl max acc l ≥ acc := by
        intro l
        induction l with
        | nil => intro acc; exact Nat.le_refl acc
        | cons x xs ih =>
          intro acc
          simp only [List.foldl_cons]
          exact Nat.le_trans (Nat.le_max_left acc x) (ih (max acc x))
      exact haux (List.ofFn ps) B
    have hbound_ge_ps : ∀ i : Fin m, bound ≥ ps i := by
      intro i
      have hmem : ps i ∈ List.ofFn ps := List.mem_ofFn.mpr ⟨i, rfl⟩
      have haux : ∀ (l : List Nat) (acc x : Nat), x ∈ l → List.foldl max acc l ≥ x := by
        intro l
        induction l with
        | nil => intro _ _ h; simp at h
        | cons y ys ih =>
          intro acc x hx
          simp only [List.foldl_cons]
          cases hx with
          | head =>
            have hge : ∀ (l' : List Nat) (a : Nat), List.foldl max a l' ≥ a := by
              intro l'
              induction l' with
              | nil => intro a; exact Nat.le_refl a
              | cons z zs ih' =>
                intro a; simp only [List.foldl_cons]
                exact Nat.le_trans (Nat.le_max_left a z) (ih' (max a z))
            exact Nat.le_trans (Nat.le_max_right acc y) (hge ys (max acc y))
          | tail _ hxs => exact ih (max acc y) x hxs
      exact haux (List.ofFn ps) B (ps i) hmem
    rcases exists_prime_gt bound with ⟨q, hq_gt, hq_prime⟩
    refine ⟨fun i => if h : i.val < m then ps ⟨i.val, h⟩ else q, ?_, ?_⟩
    · intro i
      dsimp only
      split
      · exact hps _
      · exact ⟨by omega, hq_prime⟩
    · intro i j heq
      by_cases hi : i.val < m <;> by_cases hj : j.val < m
      · simp only [hi, hj, ↓reduceDIte] at heq
        have hfin : (⟨i.val, hi⟩ : Fin m) = ⟨j.val, hj⟩ := hinj ⟨i.val, hi⟩ ⟨j.val, hj⟩ heq
        have hval : i.val = j.val := congrArg (fun x : Fin m => x.val) hfin
        exact Fin.ext hval
      · simp only [hi, hj, ↓reduceDIte] at heq
        have := hbound_ge_ps ⟨i.val, hi⟩
        omega
      · simp only [hi, hj, ↓reduceDIte] at heq
        have := hbound_ge_ps ⟨j.val, hj⟩
        omega
      · exact Fin.ext (by omega)

end PeriodicScheduling

namespace PeriodicScheduling

-- ============================================================================
-- Section 4: The q-adic Tree Compression Lemma
-- ============================================================================

/-- Well-ordering principle on Nat: if P holds for some n, it holds for a minimal n. -/
theorem exists_min_nat (P : Nat → Prop) (h : ∃ n, P n) :
    ∃ n, P n ∧ ∀ m < n, ¬ P m := by
  rcases h with ⟨n, hn⟩
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hprev : ∃ m < n, P m
    · rcases hprev with ⟨m, hmlt, hm⟩
      exact ih m hmlt hm
    · refine ⟨n, hn, ?_⟩
      intro m hmlt hm
      exact hprev ⟨m, hmlt, hm⟩

theorem pow_gt_self {q : Nat} (hq : q ≥ 2) : ∀ d : Nat, q ^ d > d
  | 0 => by simp
  | d + 1 => by
    have ih := pow_gt_self hq d
    rw [Nat.pow_succ]
    have h1 : q ^ d * q ≥ q ^ d * 2 := Nat.mul_le_mul_left (q ^ d) hq
    omega

theorem not_dvd_of_lt_pos {m : Nat} {x : Int} (hx : x ≠ 0) (hlt : x.natAbs < m) :
    ¬ ((m : Int) ∣ x) := by
  intro ⟨k, hk⟩
  have hk_ne : k ≠ 0 := by
    intro h0; subst h0; simp at hk; exact hx hk
  have hk_abs : k.natAbs ≥ 1 := by omega
  have habs : x.natAbs = m * k.natAbs := by
    rw [hk, Int.natAbs_mul, Int.natAbs_natCast]
  have hge : m * k.natAbs ≥ m * 1 := Nat.mul_le_mul_left m hk_abs
  omega

theorem pow_dvd_pow_of_le {q a b : Nat} (h : a ≤ b) : q ^ a ∣ q ^ b := by
  refine ⟨q ^ (b - a), ?_⟩
  rw [← Nat.pow_add, Nat.add_sub_cancel' h]

theorem filter_length_lt {α : Type} (l : List α) (p : α → Bool)
    (hx : ∃ x ∈ l, p x = false) : (l.filter p).length < l.length := by
  induction l with
  | nil => rcases hx with ⟨_, h, _⟩; cases h
  | cons hd tl ih =>
    rcases hx with ⟨x, hmem, hpx⟩
    simp only [List.filter_cons, List.length_cons]
    cases hmem with
    | head =>
      simp only [hpx, Bool.false_eq_true, ↓reduceIte]
      have hle : (tl.filter p).length ≤ tl.length := List.length_filter_le p tl
      omega
    | tail _ htl =>
      have hlt := ih ⟨x, htl, hpx⟩
      cases hpd : p hd
      · simp only [Bool.false_eq_true, ↓reduceIte]; omega
      · simp only [↓reduceIte, List.length_cons]; omega

/-- q-adic Tree Compression Lemma:
    For any q ≥ 2, m ≥ 1, and s : Fin m → Int, there exists r : Fin m → Nat with
    r a < q^(m - 1) preserving all non-divisibilities up to exponent m - 1. -/
theorem qadic_compress (q : Nat) (hq : q ≥ 2) :
    ∀ (m : Nat), m ≥ 1 → ∀ (s : Fin m → Int),
      ∃ r : Fin m → Nat,
        (∀ a : Fin m, r a < q ^ (m - 1)) ∧
        (∀ (a b : Fin m) (e : Nat),
          ¬ (((q ^ e : Nat) : Int) ∣ (s a - s b)) →
          ¬ (((q ^ (min e (m - 1)) : Nat) : Int) ∣ ((r a : Int) - (r b : Int)))) := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hm s
    by_cases heq : ∀ a b : Fin m, s a = s b
    · refine ⟨fun _ => 0, ?_, ?_⟩
      · intro a
        exact Nat.pow_pos (by omega)
      · intro a b e hnd
        exfalso
        apply hnd
        rw [heq a b, Int.sub_self]
        exact Int.dvd_zero _
    · have hne_ex : ∃ a b : Fin m, s a ≠ s b := by
        apply Classical.byContradiction
        intro h
        apply heq
        intro a b
        apply Classical.byContradiction
        intro hab
        exact h ⟨a, b, hab⟩
      have hm2 : m ≥ 2 := by
        rcases hne_ex with ⟨a, b, hab⟩
        have hne : a.val ≠ b.val := fun hv => hab (congrArg s (Fin.ext hv))
        omega
      -- Show there exists h such that not all differences are divisible by q^(h+1)
      have hex_h : ∃ h : Nat, ∃ a b : Fin m, ¬ (((q ^ (h + 1) : Nat) : Int) ∣ (s a - s b)) := by
        rcases hne_ex with ⟨a, b, hab⟩
        refine ⟨(s a - s b).natAbs, a, b, ?_⟩
        apply not_dvd_of_lt_pos (by omega)
        have h1 := pow_gt_self hq ((s a - s b).natAbs + 1)
        omega
      rcases exists_min_nat (fun h => ∃ a b : Fin m, ¬ (((q ^ (h + 1) : Nat) : Int) ∣ (s a - s b)))
        hex_h with ⟨h, ⟨a₁, b₁, hnd₁⟩, hmin⟩
      -- Every pair difference is divisible by q^h
      have hall_h : ∀ a b : Fin m, ((q ^ h : Nat) : Int) ∣ (s a - s b) := by
        cases h with
        | zero =>
          intro a b
          simp only [Nat.pow_zero]
          exact Int.one_dvd _
        | succ h' =>
          intro a b
          apply Classical.byContradiction
          intro hnd
          exact hmin h' (Nat.lt_succ_self h') ⟨a, b, hnd⟩
      let a₀ : Fin m := ⟨0, by omega⟩
      let qh : Int := ((q ^ h : Nat) : Int)
      have hqh_pos : qh > 0 := by
        have : q ^ h > 0 := Nat.pow_pos (by omega)
        omega
      let u : Fin m → Int := fun a => (s a - s a₀) / qh
      have hu_mul : ∀ a : Fin m, s a - s a₀ = qh * u a := by
        intro a
        have hd : qh ∣ (s a - s a₀) := hall_h a a₀
        rcases hd with ⟨k, hk⟩
        have hdiv : u a = k := by
          dsimp [u]
          rw [hk, Int.mul_ediv_cancel_left k (by omega)]
        rw [hdiv, hk]
      have hdiff_u : ∀ a b : Fin m, s a - s b = qh * (u a - u b) := by
        intro a b
        have ha := hu_mul a
        have hb := hu_mul b
        rw [Int.mul_sub]
        omega
      let digit : Fin m → Nat := fun a => (u a % (q : Int)).toNat
      let u' : Fin m → Int := fun a => u a / (q : Int)
      have hdigit_lt : ∀ a : Fin m, digit a < q := by
        intro a
        have hmod_nonneg : 0 ≤ u a % (q : Int) := Int.emod_nonneg (u a) (by omega)
        have hmod_lt : u a % (q : Int) < (q : Int) := Int.emod_lt_of_pos (u a) (by omega)
        dsimp [digit]
        omega
      have hdigit_cast : ∀ a : Fin m, (digit a : Int) = u a % (q : Int) := by
        intro a
        have hmod_nonneg : 0 ≤ u a % (q : Int) := Int.emod_nonneg (u a) (by omega)
        exact Int.toNat_of_nonneg hmod_nonneg
      have hu_decomp : ∀ a : Fin m, u a = (q : Int) * u' a + (digit a : Int) := by
        intro a
        rw [hdigit_cast a]
        have hmod := Int.emod_def (u a) (q : Int)
        dsimp [u']
        omega
      -- digit a₁ ≠ digit b₁
      have hdig_ne : digit a₁ ≠ digit b₁ := by
        intro heq_d
        apply hnd₁
        have h1 := hdiff_u a₁ b₁
        have h2 := hu_decomp a₁
        have h3 := hu_decomp b₁
        have h4 : u a₁ - u b₁ = (q : Int) * (u' a₁ - u' b₁) := by
          rw [h2, h3, heq_d, Int.mul_sub]; omega
        refine ⟨u' a₁ - u' b₁, ?_⟩
        rw [h1, h4, Nat.pow_succ, Int.natCast_mul]
        dsimp [qh]
        rw [Int.mul_assoc]
      -- Buckets by digit
      let bucket : Nat → List (Fin m) := fun c =>
        (List.finRange m).filter (fun a => digit a == c)
      have hmem_bucket : ∀ a : Fin m, a ∈ bucket (digit a) := by
        intro a
        dsimp [bucket]
        rw [List.mem_filter]
        exact ⟨List.mem_finRange a, by simp⟩
      have hbucket_lt : ∀ c : Nat, (bucket c).length < m := by
        intro c
        have hex_out : ∃ x ∈ List.finRange m, (digit x == c) = false := by
          by_cases h1 : digit a₁ = c
          · refine ⟨b₁, List.mem_finRange b₁, ?_⟩
            have : digit b₁ ≠ c := by omega
            simp [this]
          · refine ⟨a₁, List.mem_finRange a₁, ?_⟩
            simp [h1]
        have hlt := filter_length_lt (List.finRange m) (fun a => digit a == c) hex_out
        simpa [bucket, List.length_finRange] using hlt
      -- For each c with non-empty bucket, obtain compressed r_c via IH
      have hsub : ∀ c : Nat, (bucket c).length ≥ 1 →
          ∃ rc : Fin (bucket c).length → Nat,
            (∀ i, rc i < q ^ ((bucket c).length - 1)) ∧
            (∀ (i j : Fin (bucket c).length) (e : Nat),
              ¬ (((q ^ e : Nat) : Int) ∣ (u' ((bucket c)[i]) - u' ((bucket c)[j]))) →
              ¬ (((q ^ (min e ((bucket c).length - 1)) : Nat) : Int) ∣
                ((rc i : Int) - (rc j : Int)))) := by
        intro c hpos
        exact ih (bucket c).length (hbucket_lt c) hpos (fun i => u' ((bucket c)[i]))
      -- Index of a in bucket (digit a)
      have hidx_ex : ∀ a : Fin m, ∃ i : Fin (bucket (digit a)).length,
          (bucket (digit a))[i] = a := by
        intro a
        rcases List.getElem_of_mem (hmem_bucket a) with ⟨idx, hidx, heq_a⟩
        exact ⟨⟨idx, hidx⟩, heq_a⟩
      let idxOf : ∀ a : Fin m, Fin (bucket (digit a)).length :=
        fun a => Classical.choose (hidx_ex a)
      have hidxOf_spec : ∀ a : Fin m, (bucket (digit a))[idxOf a] = a :=
        fun a => Classical.choose_spec (hidx_ex a)
      have hbucket_pos : ∀ a : Fin m, (bucket (digit a)).length ≥ 1 := by
        intro a
        have := (idxOf a).isLt
        omega
      let rcOf : ∀ c : Nat, (bucket c).length ≥ 1 → (Fin (bucket c).length → Nat) :=
        fun c hpos => Classical.choose (hsub c hpos)
      have hrcOf_spec : ∀ c (hpos : (bucket c).length ≥ 1),
          (∀ i, rcOf c hpos i < q ^ ((bucket c).length - 1)) ∧
          (∀ (i j : Fin (bucket c).length) (e : Nat),
            ¬ (((q ^ e : Nat) : Int) ∣ (u' ((bucket c)[i]) - u' ((bucket c)[j]))) →
            ¬ (((q ^ (min e ((bucket c).length - 1)) : Nat) : Int) ∣
              ((rcOf c hpos i : Int) - (rcOf c hpos j : Int)))) :=
        fun c hpos => Classical.choose_spec (hsub c hpos)
      let r : Fin m → Nat := fun a =>
        digit a + q * rcOf (digit a) (hbucket_pos a) (idxOf a)
      refine ⟨r, ?_, ?_⟩
      · -- Bound: r a < q^(m - 1)
        intro a
        have hrc_lt : rcOf (digit a) (hbucket_pos a) (idxOf a) <
            q ^ ((bucket (digit a)).length - 1) :=
          (hrcOf_spec (digit a) (hbucket_pos a)).1 (idxOf a)
        have hlen_le : (bucket (digit a)).length - 1 ≤ m - 2 := by
          have := hbucket_lt (digit a)
          omega
        have hpow_le : q ^ ((bucket (digit a)).length - 1) ≤ q ^ (m - 2) :=
          Nat.pow_le_pow_right (by omega) hlen_le
        have hrc_le : rcOf (digit a) (hbucket_pos a) (idxOf a) + 1 ≤ q ^ (m - 2) := by omega
        have hda : digit a < q := hdigit_lt a
        have hpow_eq : q ^ (m - 1) = q * q ^ (m - 2) := by
          have : m - 1 = (m - 2) + 1 := by omega
          rw [this, Nat.pow_succ, Nat.mul_comm]
        rw [hpow_eq]
        dsimp [r]
        have hmul : q * (rcOf (digit a) (hbucket_pos a) (idxOf a) + 1) ≤ q * q ^ (m - 2) :=
          Nat.mul_le_mul_left q hrc_le
        rw [Nat.mul_add, Nat.mul_one] at hmul
        omega
      · -- Non-divisibility preservation
        intro a b e hnd
        have he1 : e ≥ 1 := by
          cases e with
          | zero =>
            exfalso; apply hnd
            simp only [Nat.pow_zero]
            exact Int.one_dvd _
          | succ _ => omega
        by_cases hdig_eq : digit a = digit b
        · -- Same digit bucket c
          have hs_eq : s a - s b = ((q ^ (h + 1) : Nat) : Int) * (u' a - u' b) := by
            have h1 := hdiff_u a b
            have h2 := hu_decomp a
            have h3 := hu_decomp b
            have h4 : u a - u b = (q : Int) * (u' a - u' b) := by
              rw [h2, h3, hdig_eq, Int.mul_sub]; omega
            rw [h1, h4, Nat.pow_succ, Int.natCast_mul]
            dsimp [qh]
            rw [Int.mul_assoc]
          have he_ge : e ≥ h + 1 := by
            apply Classical.byContradiction
            intro hlt
            apply hnd
            have hd_pow : ((q ^ e : Nat) : Int) ∣ ((q ^ (h + 1) : Nat) : Int) :=
              Int.ofNat_dvd.mpr (pow_dvd_pow_of_le (by omega))
            rw [hs_eq]
            exact Int.dvd_trans hd_pow (Int.dvd_mul_right _ _)
          have hnd_u' : ¬ (((q ^ (e - (h + 1)) : Nat) : Int) ∣ (u' a - u' b)) := by
            intro ⟨k, hk⟩
            apply hnd
            refine ⟨k, ?_⟩
            rw [hs_eq, hk, ← Int.mul_assoc, ← Int.natCast_mul, ← Nat.pow_add]
            have : h + 1 + (e - (h + 1)) = e := by omega
            rw [this]
          -- Cast idxOf b into bucket (digit a) using hdig_eq
          let c := digit a
          have hpos_c : (bucket c).length ≥ 1 := hbucket_pos a
          let ia : Fin (bucket c).length := idxOf a
          have hblen_eq : (bucket (digit b)).length = (bucket c).length := by
            dsimp [c]; rw [hdig_eq]
          let ib : Fin (bucket c).length :=
            ⟨(idxOf b).val, hblen_eq ▸ (idxOf b).isLt⟩
          have hia : (bucket c)[ia] = a := hidxOf_spec a
          have hib : (bucket c)[ib] = b := by
            have haux : ∀ (c₁ c₂ : Nat) (i₁ : Fin (bucket c₁).length) (i₂ : Fin (bucket c₂).length),
                c₁ = c₂ → i₁.val = i₂.val → (bucket c₁)[i₁] = (bucket c₂)[i₂] := by
              intro c₁ c₂ i₁ i₂ hc hv
              subst hc
              have : i₁ = i₂ := Fin.ext hv
              rw [this]
            rw [← hidxOf_spec b]
            exact haux c (digit b) ib (idxOf b) hdig_eq rfl
          have hrc_b : rcOf (digit b) (hbucket_pos b) (idxOf b) = rcOf c hpos_c ib := by
            have haux : ∀ (c₁ c₂ : Nat) (h₁ : (bucket c₁).length ≥ 1) (h₂ : (bucket c₂).length ≥ 1)
                (i₁ : Fin (bucket c₁).length) (i₂ : Fin (bucket c₂).length),
                c₁ = c₂ → i₁.val = i₂.val → rcOf c₁ h₁ i₁ = rcOf c₂ h₂ i₂ := by
              intro c₁ c₂ h₁ h₂ i₁ i₂ hc hv
              subst hc
              have : i₁ = i₂ := Fin.ext hv
              rw [this]
            exact haux (digit b) c (hbucket_pos b) hpos_c (idxOf b) ib hdig_eq.symm rfl
          have hnd_rc : ¬ (((q ^ (min (e - (h + 1)) ((bucket c).length - 1)) : Nat) : Int) ∣
              ((rcOf c hpos_c ia : Int) - (rcOf c hpos_c ib : Int))) := by
            have hspec := (hrcOf_spec c hpos_c).2 ia ib (e - (h + 1))
            rw [hia, hib] at hspec
            exact hspec hnd_u'
          have hr_diff : (r a : Int) - (r b : Int) =
              (q : Int) * ((rcOf c hpos_c ia : Int) - (rcOf c hpos_c ib : Int)) := by
            have hra : (r a : Int) = (c : Int) + (q : Int) * (rcOf c hpos_c ia : Int) := by
              dsimp [r, c, ia]
            have hrb : (r b : Int) = (c : Int) + (q : Int) * (rcOf c hpos_c ib : Int) := by
              dsimp [r]
              rw [hrc_b, ← hdig_eq]
            rw [hra, hrb, Int.mul_sub]
            omega
          have hexp_le : 1 + min (e - (h + 1)) ((bucket c).length - 1) ≤ min e (m - 1) := by
            have hblt := hbucket_lt c
            omega
          intro hdvd_r
          apply hnd_rc
          have hdvd_small :
              ((q ^ (1 + min (e - (h + 1)) ((bucket c).length - 1)) : Nat) : Int) ∣
              ((r a : Int) - (r b : Int)) :=
            Int.dvd_trans (Int.ofNat_dvd.mpr (pow_dvd_pow_of_le hexp_le)) hdvd_r
          rw [hr_diff, Nat.add_comm, Nat.pow_succ, Int.natCast_mul, Int.mul_comm] at hdvd_small
          rcases hdvd_small with ⟨k, hk⟩
          refine ⟨k, ?_⟩
          have hq_ne : (q : Int) ≠ 0 := by omega
          have hmul_eq : (q : Int) * ((rcOf c hpos_c ia : Int) - (rcOf c hpos_c ib : Int)) =
              (q : Int) * (((q ^ (min (e - (h + 1)) ((bucket c).length - 1)) : Nat) : Int) * k) := by
            rw [hk, Int.mul_assoc]
          exact Int.eq_of_mul_eq_mul_left hq_ne hmul_eq
        · -- Different digit buckets: q does not divide (r a - r b)
          have hmin_ge1 : min e (m - 1) ≥ 1 := by omega
          intro hdvd_r
          have hq_dvd : (q : Int) ∣ ((r a : Int) - (r b : Int)) := by
            have h1 : q ∣ q ^ (min e (m - 1)) := by
              have := pow_dvd_pow_of_le (q := q) hmin_ge1
              simpa [Nat.pow_one] using this
            exact Int.dvd_trans (Int.ofNat_dvd.mpr h1) hdvd_r
          rcases hq_dvd with ⟨k, hk⟩
          have hra : (r a : Int) = (digit a : Int) + (q : Int) * (rcOf (digit a) (hbucket_pos a) (idxOf a) : Int) := by
            dsimp [r]
          have hrb : (r b : Int) = (digit b : Int) + (q : Int) * (rcOf (digit b) (hbucket_pos b) (idxOf b) : Int) := by
            dsimp [r]
          rw [hra, hrb] at hk
          have hdiff_d : (digit a : Int) - (digit b : Int) =
              (q : Int) * (k - (rcOf (digit a) (hbucket_pos a) (idxOf a) : Int) +
                (rcOf (digit b) (hbucket_pos b) (idxOf b) : Int)) := by
            rw [Int.mul_add, Int.mul_sub]
            omega
          have hda := hdigit_lt a
          have hdb := hdigit_lt b
          have hne_z : (digit a : Int) - (digit b : Int) ≠ 0 := by omega
          have hlt_q : ((digit a : Int) - (digit b : Int)).natAbs < q := by omega
          exact not_dvd_of_lt_pos hne_z hlt_q ⟨_, hdiff_d⟩

end PeriodicScheduling

namespace PeriodicScheduling

-- ============================================================================
-- Section 5: Version 1 ∈ W[1] via Exact FPT Reduction to k-Clique
-- ============================================================================

/-- Computable primality test. -/
def isPrimeB (n : Nat) : Bool :=
  decide (n ≥ 2) && (List.range n).all (fun d => decide (d < 2) || decide (n % d ≠ 0))

theorem isPrimeB_iff (n : Nat) : isPrimeB n = true ↔ IsPrime n := by
  simp only [isPrimeB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, Bool.or_eq_true, IsPrime]
  constructor
  · rintro ⟨hn, hall⟩
    refine ⟨hn, ?_⟩
    intro d hd
    have hd_pos : d > 0 := by
      rcases hd with ⟨k, hk⟩
      cases d with
      | zero => simp at hk; omega
      | succ _ => exact Nat.succ_pos _
    have hd_le : d ≤ n := Nat.le_of_dvd (by omega) hd
    by_cases h1 : d = 1
    · exact Or.inl h1
    · by_cases h2 : d = n
      · exact Or.inr h2
      · exfalso
        have hlt : d < n := by omega
        rcases hall d hlt with hlt2 | hmod
        · omega
        · exact hmod (Nat.mod_eq_zero_of_dvd hd)
  · rintro ⟨hn, hdiv⟩
    refine ⟨hn, ?_⟩
    intro d hdlt
    by_cases hd2 : d < 2
    · exact Or.inl hd2
    · right
      intro hmod
      have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero hmod
      rcases hdiv d hdvd with h1 | h2 <;> omega

/-- List of all primes strictly less than k. -/
def smallPrimes (k : Nat) : List Nat :=
  (List.range k).filter isPrimeB

theorem mem_smallPrimes {k q : Nat} : q ∈ smallPrimes k ↔ q < k ∧ IsPrime q := by
  simp [smallPrimes, isPrimeB_iff]

theorem nodup_filter {α : Type} (p : α → Bool) : ∀ {l : List α}, l.Nodup → (l.filter p).Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    rw [List.nodup_cons] at h
    simp only [List.filter_cons]
    cases p x
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact nodup_filter p h.2
    · simp only [↓reduceIte, List.nodup_cons]
      exact ⟨fun hmem => h.1 (List.mem_filter.mp hmem).1, nodup_filter p h.2⟩

theorem nodup_getElem_ne {α : Type} {l : List α} (hnd : l.Nodup) :
    ∀ (i j : Nat) (hi : i < l.length) (hj : j < l.length), i ≠ j → l[i] ≠ l[j] := by
  induction l with
  | nil => intro i _ hi; simp at hi
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    intro i j hi hj hne
    cases i with
    | zero =>
      cases j with
      | zero => exact False.elim (hne rfl)
      | succ j' =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ]
        intro heq
        exact hnd.1 (heq ▸ List.getElem_mem (Nat.lt_of_succ_lt_succ hj))
    | succ i' =>
      cases j with
      | zero =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ]
        intro heq
        exact hnd.1 (heq.symm ▸ List.getElem_mem (Nat.lt_of_succ_lt_succ hi))
      | succ j' =>
        simp only [List.getElem_cons_succ]
        exact ih hnd.2 i' j' (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) (by omega)

theorem smallPrimes_nodup (k : Nat) :
    ∀ (i j : Nat) (hi : i < (smallPrimes k).length) (hj : j < (smallPrimes k).length),
      i ≠ j → (smallPrimes k)[i] ≠ (smallPrimes k)[j] :=
  nodup_getElem_ne (nodup_filter isPrimeB List.nodup_range)

/-- The (k-1)-smooth truncation modulus Q_k = ∏_{q < k prime} q^(k - 1). -/
def smoothModulus (k : Nat) : Nat :=
  listProd ((smallPrimes k).map (fun q => q ^ (k - 1)))

theorem listProd_pos : ∀ {ms : List Nat}, (∀ m ∈ ms, m > 0) → listProd ms > 0
  | [], _ => by simp [listProd]
  | m :: ms, h => by
    simp only [listProd]
    exact Nat.mul_pos (h m (List.Mem.head ms)) (listProd_pos (fun x hx => h x (List.Mem.tail m hx)))

theorem smoothModulus_pos (k : Nat) : smoothModulus k > 0 := by
  apply listProd_pos
  intro m hm
  rw [List.mem_map] at hm
  rcases hm with ⟨q, hq, rfl⟩
  have hqp := (mem_smallPrimes.mp hq).2
  exact Nat.pow_pos (by have := hqp.1; omega)

theorem prime_pow_dvd_smoothModulus {k q : Nat} (hq : IsPrime q) (hlt : q < k) :
    q ^ (k - 1) ∣ smoothModulus k := by
  apply dvd_listProd
  rw [List.mem_map]
  exact ⟨q, mem_smallPrimes.mpr ⟨hlt, hq⟩, rfl⟩

theorem coprime_smoothModulus_of_prime_ge {k q : Nat} (hq : IsPrime q) (hge : q ≥ k) :
    Nat.gcd q (smoothModulus k) = 1 := by
  apply coprime_listProd
  intro m hm
  rw [List.mem_map] at hm
  rcases hm with ⟨p, hp, rfl⟩
  rcases mem_smallPrimes.mp hp with ⟨hplt, hp_prime⟩
  exact coprime_pow_right (prime_ne_coprime hq hp_prime (by omega)) (k - 1)

/-- Prime-power divisibility decomposition:
    if g ≥ 1 and g ∤ d, then some prime power q^e ∣ g satisfies q^e ∤ d. -/
theorem not_dvd_exists_prime_pow : ∀ (g : Nat), g ≥ 1 → ∀ (d : Int),
    ¬ ((g : Int) ∣ d) →
    ∃ q e : Nat, IsPrime q ∧ e ≥ 1 ∧ q ^ e ∣ g ∧ ¬ (((q ^ e : Nat) : Int) ∣ d) := by
  intro g
  induction g using Nat.strongRecOn with
  | ind g ih =>
    intro hg d hnd
    by_cases hg1 : g = 1
    · subst hg1
      exfalso; exact hnd (Int.one_dvd d)
    · have hg2 : g ≥ 2 := by omega
      rcases exists_prime_dvd g hg2 with ⟨q, hqp, hqg⟩
      -- Extract maximal power q^e dividing g
      have hex_max : ∃ e : Nat, ¬ (q ^ (e + 1) ∣ g) := by
        refine ⟨g, ?_⟩
        intro hd
        have hle := Nat.le_of_dvd (by omega) hd
        have hgt := pow_gt_self hqp.1 (g + 1)
        omega
      rcases exists_min_nat (fun e => ¬ (q ^ (e + 1) ∣ g)) hex_max with ⟨e, hnd_succ, hmin⟩
      have he1 : e ≥ 1 := by
        cases e with
        | zero => exfalso; exact hnd_succ (by simpa using hqg)
        | succ _ => omega
      have hqe_dvd : q ^ e ∣ g := by
        apply Classical.byContradiction
        intro h
        exact hmin (e - 1) (by omega) (by
          have : e - 1 + 1 = e := by omega
          rw [this]; exact h)
      rcases hqe_dvd with ⟨m, hm⟩
      have hm_pos : m ≥ 1 := by
        cases m with
        | zero => simp at hm; omega
        | succ _ => omega
      have hq_nd_m : ¬ (q ∣ m) := by
        intro ⟨t, ht⟩
        apply hnd_succ
        refine ⟨t, ?_⟩
        rw [hm, ht, Nat.pow_succ, Nat.mul_assoc]
      have hcop : Nat.gcd (q ^ e) m = 1 :=
        coprime_pow_left (prime_coprime_of_not_dvd hqp hq_nd_m) e
      by_cases hqe_d : ((q ^ e : Nat) : Int) ∣ d
      · have hm_nd : ¬ ((m : Int) ∣ d) := by
          intro hmd
          apply hnd
          rw [hm]
          exact coprime_mul_dvd hcop hqe_d hmd
        have hm_lt : m < g := by
          have hqe_ge2 : q ^ e ≥ 2 := by
            have h1 : q ^ 1 ≤ q ^ e := Nat.pow_le_pow_right (by have := hqp.1; omega) he1
            have := hqp.1
            simp at h1
            omega
          have hmul : 2 * m ≤ q ^ e * m := Nat.mul_le_mul_right m hqe_ge2
          omega
        rcases ih m hm_lt hm_pos d hm_nd with ⟨q', e', hq'p, he'1, hq'm, hq'nd⟩
        exact ⟨q', e', hq'p, he'1, Nat.dvd_trans hq'm ⟨q ^ e, by rw [hm, Nat.mul_comm]⟩, hq'nd⟩
      · exact ⟨q, e, hqp, he1, ⟨m, hm⟩, hqe_d⟩

/-- A pair (p₁, p₂) is k-free if gcd(p₁, p₂) has a prime factor ≥ k. -/
def IsFreePair (p₁ p₂ k : Nat) : Prop :=
  ∃ q : Nat, IsPrime q ∧ q ≥ k ∧ q ∣ Nat.gcd p₁ p₂

/-- Edge relation of the FPT-constructed k-Clique graph H for Version 1.
    Vertex set: Fin n × Fin (smoothModulus k), of size n * Q_k = f(k) * n. -/
def V1Adj {n : Nat} (p : Fin n → Nat) (k : Nat)
    (u v : Fin n × Fin (smoothModulus k)) : Prop :=
  u.1 ≠ v.1 ∧
  (IsFreePair (p u.1) (p v.1) k ∨
    ¬ (((Nat.gcd (Nat.gcd (p u.1) (smoothModulus k)) (Nat.gcd (p v.1) (smoothModulus k)) : Nat) : Int) ∣
      ((u.2.val : Int) - (v.2.val : Int))))

theorem V1Adj_symm {n : Nat} (p : Fin n → Nat) (k : Nat)
    (u v : Fin n × Fin (smoothModulus k)) (h : V1Adj p k u v) : V1Adj p k v u := by
  refine ⟨h.1.symm, ?_⟩
  rcases h.2 with ⟨q, hqp, hge, hd⟩ | hnd
  · left
    exact ⟨q, hqp, hge, by rw [Nat.gcd_comm]; exact hd⟩
  · right
    intro hd
    apply hnd
    rw [Nat.gcd_comm]
    rcases hd with ⟨c, hc⟩
    exact ⟨-c, by rw [Int.mul_neg]; omega⟩

theorem V1Adj_loopless {n : Nat} (p : Fin n → Nat) (k : Nat)
    (u : Fin n × Fin (smoothModulus k)) : ¬ V1Adj p k u u :=
  fun h => h.1 rfl

/-- Helper: stripping all primes < k from g gives > 1 iff g has a prime factor ≥ k. -/
def stripPrime (g q : Nat) : Nat :=
  if _h : q ≥ 2 ∧ g > 0 ∧ g % q = 0 then
    stripPrime (g / q) q
  else
    g
termination_by g
decreasing_by
  exact Nat.div_lt_self _h.2.1 (by omega)

def stripSmallPrimes (g k : Nat) : Nat :=
  (smallPrimes k).foldl stripPrime g

theorem stripPrime_dvd (g q : Nat) : stripPrime g q ∣ g := by
  induction g using Nat.strongRecOn with
  | ind g ih =>
    rw [stripPrime]
    split
    · next h =>
      have hlt : g / q < g := Nat.div_lt_self h.2.1 (by omega)
      have hd1 : stripPrime (g / q) q ∣ g / q := ih (g / q) hlt
      have hd2 : g / q ∣ g := ⟨q, by
        have := Nat.div_add_mod g q
        rw [h.2.2, Nat.add_zero, Nat.mul_comm] at this
        exact this.symm⟩
      exact Nat.dvd_trans hd1 hd2
    · exact Nat.dvd_refl g

theorem stripPrime_not_dvd (g q : Nat) (hq : q ≥ 2) (hg : g > 0) : ¬ (q ∣ stripPrime g q) := by
  induction g using Nat.strongRecOn with
  | ind g ih =>
    rw [stripPrime]
    split
    · next h =>
      have hlt : g / q < g := Nat.div_lt_self h.2.1 (by omega)
      have hpos : g / q > 0 := by
        have hd := Nat.dvd_of_mod_eq_zero h.2.2
        have hle := Nat.le_of_dvd h.2.1 hd
        exact Nat.div_pos hle (by omega)
      exact ih (g / q) hlt hpos
    · next h =>
      intro hd
      apply h
      exact ⟨hq, hg, Nat.mod_eq_zero_of_dvd hd⟩

theorem stripPrime_preserves_prime_dvd (g q p : Nat) (hq : IsPrime q) (hp : IsPrime p)
    (hne : p ≠ q) : p ∣ g → p ∣ stripPrime g q := by
  induction g using Nat.strongRecOn with
  | ind g ih =>
    intro hpg
    rw [stripPrime]
    split
    · next h =>
      have hlt : g / q < g := Nat.div_lt_self h.2.1 (by omega)
      have hmul : g = q * (g / q) := by
        have := Nat.div_add_mod g q
        rw [h.2.2, Nat.add_zero] at this
        exact this.symm
      rw [hmul] at hpg
      have hcop : Nat.gcd p q = 1 := prime_ne_coprime hp hq hne
      exact ih (g / q) hlt (coprime_dvd_of_dvd_mul_left hcop hpg)
    · exact hpg

/-- Polynomial-time computable test for IsFreePair: stripping all primes < k leaves > 1. -/
theorem stripSmallPrimes_gt_one_iff (g k : Nat) (hg : g > 0) :
    stripSmallPrimes g k > 1 ↔ ∃ q : Nat, IsPrime q ∧ q ≥ k ∧ q ∣ g := by
  have hdvd : ∀ (l : List Nat) (x : Nat), l.foldl stripPrime x ∣ x := by
    intro l
    induction l with
    | nil => intro x; exact Nat.dvd_refl x
    | cons q qs ih =>
      intro x; simp only [List.foldl_cons]
      exact Nat.dvd_trans (ih (stripPrime x q)) (stripPrime_dvd x q)
  have hpos : ∀ (l : List Nat) (x : Nat), x > 0 → l.foldl stripPrime x > 0 := by
    intro l
    induction l with
    | nil => intro x hx; exact hx
    | cons q qs ih =>
      intro x hx; simp only [List.foldl_cons]
      apply ih
      have hsp_pos : ∀ y : Nat, y > 0 → stripPrime y q > 0 := by
        intro y
        induction y using Nat.strongRecOn with
        | ind y ihy =>
          intro hy
          rw [stripPrime]
          split
          · next h =>
            have hlt : y / q < y := Nat.div_lt_self h.2.1 (by omega)
            have hdiv_pos : y / q > 0 :=
              Nat.div_pos (Nat.le_of_dvd h.2.1 (Nat.dvd_of_mod_eq_zero h.2.2)) (by omega)
            exact ihy (y / q) hlt hdiv_pos
          · exact hy
      exact hsp_pos x hx
  have hnot_mem : ∀ (l : List Nat) (x : Nat), x > 0 → (∀ q ∈ l, q ≥ 2) →
      ∀ q ∈ l, ¬ (q ∣ l.foldl stripPrime x) := by
    intro l
    induction l with
    | nil => intro _ _ _ _ h; cases h
    | cons q₀ qs ih =>
      intro x hx hall q hq
      simp only [List.foldl_cons]
      have hx' : stripPrime x q₀ > 0 := by
        have := hpos [q₀] x hx; simpa using this
      cases hq with
      | head =>
        intro hd
        have hd' : q₀ ∣ stripPrime x q₀ := Nat.dvd_trans hd (hdvd qs (stripPrime x q₀))
        exact stripPrime_not_dvd x q₀ (hall q₀ (List.Mem.head qs)) hx hd'
      | tail _ hqs =>
        exact ih (stripPrime x q₀) hx' (fun y hy => hall y (List.Mem.tail q₀ hy)) q hqs
  have hpres : ∀ (l : List Nat) (x p : Nat), (∀ q ∈ l, IsPrime q) → IsPrime p →
      (∀ q ∈ l, p ≠ q) → p ∣ x → p ∣ l.foldl stripPrime x := by
    intro l
    induction l with
    | nil => intro _ _ _ _ _ h; exact h
    | cons q₀ qs ih =>
      intro x p hall hp hne hpx
      simp only [List.foldl_cons]
      apply ih (stripPrime x q₀) p
      · intro y hy; exact hall y (List.Mem.tail q₀ hy)
      · exact hp
      · intro y hy; exact hne y (List.Mem.tail q₀ hy)
      · exact stripPrime_preserves_prime_dvd x q₀ p
          (hall q₀ (List.Mem.head qs)) hp (hne q₀ (List.Mem.head qs)) hpx
  constructor
  · intro hgt1
    rcases exists_prime_dvd (stripSmallPrimes g k) (by omega) with ⟨q, hqp, hqd⟩
    refine ⟨q, hqp, ?_, Nat.dvd_trans hqd (hdvd (smallPrimes k) g)⟩
    apply Classical.byContradiction
    intro hlt
    have hmem : q ∈ smallPrimes k := mem_smallPrimes.mpr ⟨by omega, hqp⟩
    exact hnot_mem (smallPrimes k) g hg
      (fun y hy => (mem_smallPrimes.mp hy).2.1) q hmem hqd
  · rintro ⟨q, hqp, hge, hqg⟩
    have hq_dvd : q ∣ stripSmallPrimes g k := by
      apply hpres (smallPrimes k) g q
      · intro y hy; exact (mem_smallPrimes.mp hy).2
      · exact hqp
      · intro y hy; have := (mem_smallPrimes.mp hy).1; omega
      · exact hqg
    have hsp_pos : stripSmallPrimes g k > 0 := hpos (smallPrimes k) g hg
    have hle := Nat.le_of_dvd hsp_pos hq_dvd
    have := hqp.1
    omega

/-- MAIN THEOREM A (Version 1 ∈ W[1]):
    Exact FPT equivalence between Fernau's Periodic Scheduling Version 1 and k-Clique
    on the graph V1Adj of size n * Q_k = f(k) * n. -/
theorem version1_iff_kclique (n : Nat) (p : Fin n → Nat) (hp : ∀ i : Fin n, p i > 0)
    (k : Nat) (hk : k ≥ 1) :
    Version1Yes n p k ↔ HasKClique (Fin n × Fin (smoothModulus k)) (V1Adj p k) k := by
  let Q := smoothModulus k
  have hQ_pos : Q > 0 := smoothModulus_pos k
  constructor
  · -- Forward direction: Version1Yes → HasKClique
    rintro ⟨idx, s, hinj, hdisj⟩
    -- For each prime q ∈ smallPrimes k, compress s modulo q^(k-1)
    have hcomp_ex : ∀ q : Nat, q ∈ smallPrimes k →
        ∃ r : Fin k → Nat,
          (∀ a : Fin k, r a < q ^ (k - 1)) ∧
          (∀ (a b : Fin k) (e : Nat),
            ¬ (((q ^ e : Nat) : Int) ∣ (s a - s b)) →
            ¬ (((q ^ (min e (k - 1)) : Nat) : Int) ∣ ((r a : Int) - (r b : Int)))) := by
      intro q hq
      have hqp := (mem_smallPrimes.mp hq).2
      exact qadic_compress q hqp.1 k hk s
    let rAt : ∀ q : Nat, q ∈ smallPrimes k → (Fin k → Nat) :=
      fun q hq => Classical.choose (hcomp_ex q hq)
    have hrAt_spec : ∀ (q : Nat) (hq : q ∈ smallPrimes k),
        (∀ a : Fin k, rAt q hq a < q ^ (k - 1)) ∧
        (∀ (a b : Fin k) (e : Nat),
          ¬ (((q ^ e : Nat) : Int) ∣ (s a - s b)) →
          ¬ (((q ^ (min e (k - 1)) : Nat) : Int) ∣ ((rAt q hq a : Int) - (rAt q hq b : Int)))) :=
      fun q hq => Classical.choose_spec (hcomp_ex q hq)
    -- Combine across all primes q < k using CRT
    have hcrt_ex : ∀ a : Fin k,
        ∃ x : Int, ∀ (q : Nat) (hq : q ∈ smallPrimes k),
          ((q ^ (k - 1) : Nat) : Int) ∣ (x - (rAt q hq a : Int)) := by
      intro a
      let pairs : List (Nat × Int) :=
        (smallPrimes k).attach.map (fun ⟨q, hq⟩ => (q ^ (k - 1), (rAt q hq a : Int)))
      have hcop : ∀ (i j : Nat) (hi : i < pairs.length) (hj : j < pairs.length),
          i ≠ j → Nat.gcd pairs[i].1 pairs[j].1 = 1 := by
        intro i j hi hj hne
        have hi' : i < (smallPrimes k).length := by simpa [pairs] using hi
        have hj' : j < (smallPrimes k).length := by simpa [pairs] using hj
        have hpi : pairs[i].1 = ((smallPrimes k)[i]) ^ (k - 1) := by simp [pairs]
        have hpj : pairs[j].1 = ((smallPrimes k)[j]) ^ (k - 1) := by simp [pairs]
        rw [hpi, hpj]
        have hq1 := (mem_smallPrimes.mp (List.getElem_mem hi')).2
        have hq2 := (mem_smallPrimes.mp (List.getElem_mem hj')).2
        have hqne := smallPrimes_nodup k i j hi' hj' hne
        exact coprime_pow_left (coprime_pow_right (prime_ne_coprime hq1 hq2 hqne) (k - 1)) (k - 1)
      rcases crt_list pairs hcop with ⟨x, hx⟩
      refine ⟨x, ?_⟩
      intro q hq
      rcases List.getElem_of_mem hq with ⟨i, hi, heq⟩
      have hi_p : i < pairs.length := by simpa [pairs] using hi
      have hxi := hx i hi_p
      have h1 : pairs[i].1 = q ^ (k - 1) := by simp [pairs, heq]
      have h2 : pairs[i].2 = (rAt q hq a : Int) := by
        simp only [pairs, List.getElem_map, List.getElem_attach]
        congr 1
        have : ∀ (q₁ q₂ : Nat) (h₁ : q₁ ∈ smallPrimes k) (h₂ : q₂ ∈ smallPrimes k),
            q₁ = q₂ → rAt q₁ h₁ a = rAt q₂ h₂ a := by
          intro q₁ q₂ h₁ h₂ hqq; subst hqq; rfl
        exact this _ _ (List.getElem_mem hi) hq heq
      rw [h1, h2] at hxi
      exact hxi
    let xOf : Fin k → Int := fun a => Classical.choose (hcrt_ex a)
    have hxOf_spec : ∀ (a : Fin k) (q : Nat) (hq : q ∈ smallPrimes k),
        ((q ^ (k - 1) : Nat) : Int) ∣ (xOf a - (rAt q hq a : Int)) :=
      fun a => Classical.choose_spec (hcrt_ex a)
    -- Reduce xOf a modulo Q to land in Fin Q
    let rFin : Fin k → Fin Q := fun a =>
      ⟨(xOf a % (Q : Int)).toNat, by
        have h1 : 0 ≤ xOf a % (Q : Int) := Int.emod_nonneg (xOf a) (by omega)
        have h2 : xOf a % (Q : Int) < (Q : Int) := Int.emod_lt_of_pos (xOf a) (by omega)
        omega⟩
    have hrFin_cong : ∀ a : Fin k, (Q : Int) ∣ (xOf a - ((rFin a).val : Int)) := by
      intro a
      have h1 : 0 ≤ xOf a % (Q : Int) := Int.emod_nonneg (xOf a) (by omega)
      have hcast : ((rFin a).val : Int) = xOf a % (Q : Int) := Int.toNat_of_nonneg h1
      rw [hcast]
      refine ⟨xOf a / (Q : Int), ?_⟩
      have hmod := Int.emod_def (xOf a) (Q : Int)
      omega
    refine ⟨fun a => (idx a, rFin a), ?_⟩
    intro a b hab
    refine ⟨fun h => hab (hinj a b h), ?_⟩
    by_cases hfree : IsFreePair (p (idx a)) (p (idx b)) k
    · exact Or.inl hfree
    · right
      have hnd_s : ¬ (((Nat.gcd (p (idx a)) (p (idx b)) : Nat) : Int) ∣ (s a - s b)) :=
        (periodicDisjoint_iff_not_gcd_dvd (s a) (p (idx a)) (s b) (p (idx b))
          (hp (idx a)) (hp (idx b))).mp (hdisj a b hab)
      have hg_pos : Nat.gcd (p (idx a)) (p (idx b)) ≥ 1 :=
        Nat.gcd_pos_of_pos_left (p (idx b)) (hp (idx a))
      rcases not_dvd_exists_prime_pow (Nat.gcd (p (idx a)) (p (idx b))) hg_pos (s a - s b) hnd_s
        with ⟨q, e, hqp, he1, hqe_dvd, hqe_nd⟩
      have hq_lt : q < k := by
        apply Classical.byContradiction
        intro hge
        apply hfree
        have hq_dvd_qe : q ∣ q ^ e := by
          have := pow_dvd_pow_of_le (q := q) he1
          simpa [Nat.pow_one] using this
        exact ⟨q, hqp, by omega, Nat.dvd_trans hq_dvd_qe hqe_dvd⟩
      have hq_mem : q ∈ smallPrimes k := mem_smallPrimes.mpr ⟨hq_lt, hqp⟩
      have hnd_rAt : ¬ (((q ^ (min e (k - 1)) : Nat) : Int) ∣
          ((rAt q hq_mem a : Int) - (rAt q hq_mem b : Int))) :=
        (hrAt_spec q hq_mem).2 a b e hqe_nd
      -- Transfer non-divisibility from rAt to rFin
      have hqe_dvd_Q : q ^ (k - 1) ∣ Q := prime_pow_dvd_smoothModulus hqp hq_lt
      have hmin_dvd_qk : q ^ (min e (k - 1)) ∣ q ^ (k - 1) :=
        pow_dvd_pow_of_le (Nat.min_le_right e (k - 1))
      have hmin_dvd_Q : q ^ (min e (k - 1)) ∣ Q := Nat.dvd_trans hmin_dvd_qk hqe_dvd_Q
      have hmin_dvd_pa : q ^ (min e (k - 1)) ∣ p (idx a) :=
        Nat.dvd_trans (pow_dvd_pow_of_le (Nat.min_le_left e (k - 1)))
          (Nat.dvd_trans hqe_dvd (Nat.gcd_dvd_left _ _))
      have hmin_dvd_pb : q ^ (min e (k - 1)) ∣ p (idx b) :=
        Nat.dvd_trans (pow_dvd_pow_of_le (Nat.min_le_left e (k - 1)))
          (Nat.dvd_trans hqe_dvd (Nat.gcd_dvd_right _ _))
      have hmin_dvd_gt :
          q ^ (min e (k - 1)) ∣ Nat.gcd (Nat.gcd (p (idx a)) Q) (Nat.gcd (p (idx b)) Q) :=
        Nat.dvd_gcd (Nat.dvd_gcd hmin_dvd_pa hmin_dvd_Q) (Nat.dvd_gcd hmin_dvd_pb hmin_dvd_Q)
      intro hdvd_gt
      apply hnd_rAt
      have hdvd_rf :
          ((q ^ (min e (k - 1)) : Nat) : Int) ∣ (((rFin a).val : Int) - ((rFin b).val : Int)) :=
        Int.dvd_trans (Int.ofNat_dvd.mpr hmin_dvd_gt) hdvd_gt
      have hca : ((q ^ (min e (k - 1)) : Nat) : Int) ∣ (xOf a - (rAt q hq_mem a : Int)) :=
        Int.dvd_trans (Int.ofNat_dvd.mpr hmin_dvd_qk) (hxOf_spec a q hq_mem)
      have hcb : ((q ^ (min e (k - 1)) : Nat) : Int) ∣ (xOf b - (rAt q hq_mem b : Int)) :=
        Int.dvd_trans (Int.ofNat_dvd.mpr hmin_dvd_qk) (hxOf_spec b q hq_mem)
      have hra : ((q ^ (min e (k - 1)) : Nat) : Int) ∣ (xOf a - ((rFin a).val : Int)) :=
        Int.dvd_trans (Int.ofNat_dvd.mpr hmin_dvd_Q) (hrFin_cong a)
      have hrb : ((q ^ (min e (k - 1)) : Nat) : Int) ∣ (xOf b - ((rFin b).val : Int)) :=
        Int.dvd_trans (Int.ofNat_dvd.mpr hmin_dvd_Q) (hrFin_cong b)
      have hcomb := Int.dvd_add (Int.dvd_sub hdvd_rf (Int.dvd_sub hca hra)) (Int.dvd_sub hcb hrb)
      have heq_int :
          (((rFin a).val : Int) - ((rFin b).val : Int) -
            ((xOf a - (rAt q hq_mem a : Int)) - (xOf a - ((rFin a).val : Int)))) +
            ((xOf b - (rAt q hq_mem b : Int)) - (xOf b - ((rFin b).val : Int))) =
          (rAt q hq_mem a : Int) - (rAt q hq_mem b : Int) := by omega
      rw [heq_int] at hcomb
      exact hcomb
  · -- Backward direction: HasKClique → Version1Yes
    rintro ⟨f, hf⟩
    let idx : Fin k → Fin n := fun a => (f a).1
    have hinj : ∀ a b : Fin k, idx a = idx b → a = b := by
      intro a b hab
      apply Classical.byContradiction
      intro hne
      exact (hf a b hne).1 hab
    -- Collect all primes q ≥ k dividing any p (idx a)
    let Pprod : Nat := listProd ((List.finRange k).map (fun a => p (idx a)))
    have hPprod_pos : Pprod > 0 := by
      apply listProd_pos
      intro m hm
      rw [List.mem_map] at hm
      rcases hm with ⟨a, _, rfl⟩
      exact hp (idx a)
    let largePrimes : List Nat :=
      (List.range (Pprod + 1)).filter (fun q => decide (q ≥ k) && isPrimeB q)
    have hmem_large : ∀ q : Nat, q ∈ largePrimes ↔ q ≤ Pprod ∧ q ≥ k ∧ IsPrime q := by
      intro q
      simp only [largePrimes, List.mem_filter, List.mem_range, Bool.and_eq_true,
        decide_eq_true_eq, isPrimeB_iff]
      constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨by omega, h2, h3⟩
      · rintro ⟨h1, h2, h3⟩; exact ⟨by omega, h2, h3⟩
    have hlarge_nodup :
        ∀ (i j : Nat) (hi : i < largePrimes.length) (hj : j < largePrimes.length),
          i ≠ j → largePrimes[i] ≠ largePrimes[j] :=
      nodup_getElem_ne (nodup_filter _ List.nodup_range)
    -- For each a : Fin k, use CRT to get s a ≡ (f a).2 (mod Q) and s a ≡ a (mod q) for q ∈ largePrimes
    have hs_ex : ∀ a : Fin k, ∃ sa : Int,
        ((Q : Int) ∣ (sa - ((f a).2.val : Int))) ∧
        (∀ q ∈ largePrimes, (q : Int) ∣ (sa - (a.val : Int))) := by
      intro a
      let pairs : List (Nat × Int) :=
        (Q, ((f a).2.val : Int)) :: largePrimes.map (fun q => (q, (a.val : Int)))
      have hcop : ∀ (i j : Nat) (hi : i < pairs.length) (hj : j < pairs.length),
          i ≠ j → Nat.gcd pairs[i].1 pairs[j].1 = 1 := by
        intro i j hi hj hne
        cases i with
        | zero =>
          cases j with
          | zero => exact False.elim (hne rfl)
          | succ j' =>
            have hj' : j' < largePrimes.length := by simpa [pairs] using hj
            have hq := (hmem_large largePrimes[j']).mp (List.getElem_mem hj')
            simp only [pairs, List.getElem_cons_zero, List.getElem_cons_succ, List.getElem_map]
            rw [Nat.gcd_comm]
            exact coprime_smoothModulus_of_prime_ge hq.2.2 hq.2.1
        | succ i' =>
          cases j with
          | zero =>
            have hi' : i' < largePrimes.length := by simpa [pairs] using hi
            have hq := (hmem_large largePrimes[i']).mp (List.getElem_mem hi')
            simp only [pairs, List.getElem_cons_zero, List.getElem_cons_succ, List.getElem_map]
            exact coprime_smoothModulus_of_prime_ge hq.2.2 hq.2.1
          | succ j' =>
            have hi' : i' < largePrimes.length := by simpa [pairs] using hi
            have hj' : j' < largePrimes.length := by simpa [pairs] using hj
            have hqi := (hmem_large largePrimes[i']).mp (List.getElem_mem hi')
            have hqj := (hmem_large largePrimes[j']).mp (List.getElem_mem hj')
            have hqne := hlarge_nodup i' j' hi' hj' (by omega)
            simp only [pairs, List.getElem_cons_succ, List.getElem_map]
            exact prime_ne_coprime hqi.2.2 hqj.2.2 hqne
      rcases crt_list pairs hcop with ⟨sa, hsa⟩
      refine ⟨sa, ?_, ?_⟩
      · have h0 := hsa 0 (by simp [pairs])
        simpa [pairs] using h0
      · intro q hq
        rcases List.getElem_of_mem hq with ⟨i, hi, heq⟩
        have hsi := hsa (i + 1) (by simp [pairs]; omega)
        simp only [pairs, List.getElem_cons_succ, List.getElem_map, heq] at hsi
        exact hsi
    let s : Fin k → Int := fun a => Classical.choose (hs_ex a)
    have hs_spec : ∀ a : Fin k,
        ((Q : Int) ∣ (s a - ((f a).2.val : Int))) ∧
        (∀ q ∈ largePrimes, (q : Int) ∣ (s a - (a.val : Int))) :=
      fun a => Classical.choose_spec (hs_ex a)
    refine ⟨idx, s, hinj, ?_⟩
    intro a b hab
    rw [periodicDisjoint_iff_not_gcd_dvd (s a) (p (idx a)) (s b) (p (idx b))
      (hp (idx a)) (hp (idx b))]
    rcases (hf a b hab).2 with ⟨q, hqp, hq_ge, hq_dvd⟩ | hnd_gt
    · -- Free pair: prime q ≥ k divides gcd(p(idx a), p(idx b))
      have hq_dvd_pa : q ∣ p (idx a) := Nat.dvd_trans hq_dvd (Nat.gcd_dvd_left _ _)
      have hpa_dvd_P : p (idx a) ∣ Pprod :=
        dvd_listProd (List.mem_map.mpr ⟨a, List.mem_finRange a, rfl⟩)
      have hq_le_P : q ≤ Pprod := Nat.le_of_dvd hPprod_pos (Nat.dvd_trans hq_dvd_pa hpa_dvd_P)
      have hq_mem : q ∈ largePrimes := (hmem_large q).mpr ⟨hq_le_P, hq_ge, hqp⟩
      intro hdvd_g
      have hq_dvd_s : (q : Int) ∣ (s a - s b) :=
        Int.dvd_trans (Int.ofNat_dvd.mpr hq_dvd) hdvd_g
      have hqa := (hs_spec a).2 q hq_mem
      have hqb := (hs_spec b).2 q hq_mem
      have hq_dvd_ab : (q : Int) ∣ ((a.val : Int) - (b.val : Int)) := by
        have h1 := Int.dvd_sub (Int.dvd_sub hq_dvd_s hqa) (Int.dvd_neg.mpr hqb)
        have heq : s a - s b - (s a - (a.val : Int)) - -(s b - (b.val : Int)) =
            (a.val : Int) - (b.val : Int) := by omega
        rw [heq] at h1
        exact h1
      have hne_z : (a.val : Int) - (b.val : Int) ≠ 0 := by
        intro h0; exact hab (Fin.ext (by omega))
      have hlt_q : ((a.val : Int) - (b.val : Int)).natAbs < q := by
        have ha := a.isLt
        have hb := b.isLt
        omega
      exact not_dvd_of_lt_pos hne_z hlt_q hq_dvd_ab
    · -- Non-free pair: gcd(gcd(p_a, Q), gcd(p_b, Q)) does not divide (f a).2 - (f b).2
      intro hdvd_g
      apply hnd_gt
      let gt := Nat.gcd (Nat.gcd (p (idx a)) Q) (Nat.gcd (p (idx b)) Q)
      have hgt_dvd_g : gt ∣ Nat.gcd (p (idx a)) (p (idx b)) :=
        Nat.dvd_gcd (Nat.dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _))
                    (Nat.dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _))
      have hgt_dvd_Q : gt ∣ Q :=
        Nat.dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
      have h1 : (gt : Int) ∣ (s a - s b) := Int.dvd_trans (Int.ofNat_dvd.mpr hgt_dvd_g) hdvd_g
      have h2 : (gt : Int) ∣ (s a - ((f a).2.val : Int)) :=
        Int.dvd_trans (Int.ofNat_dvd.mpr hgt_dvd_Q) (hs_spec a).1
      have h3 : (gt : Int) ∣ (s b - ((f b).2.val : Int)) :=
        Int.dvd_trans (Int.ofNat_dvd.mpr hgt_dvd_Q) (hs_spec b).1
      have hcomb := Int.dvd_add (Int.dvd_sub h1 h2) h3
      have heq : s a - s b - (s a - ((f a).2.val : Int)) + (s b - ((f b).2.val : Int)) =
          ((f a).2.val : Int) - ((f b).2.val : Int) := by omega
      rw [heq] at hcomb
      exact hcomb

end PeriodicScheduling


namespace PeriodicScheduling

-- ============================================================================
-- Section 6: Unified Prime-Product Reductions for Version 1 W[1]-Hardness
--            and Version 3 para-NP-Completeness (With & Without Start Days)
-- ============================================================================

/-- Encode an ordered pair (u, v) ∈ Fin n × Fin n as a Fin (n * n). -/
def pairIdx {n : Nat} (u v : Fin n) : Fin (n * n) :=
  ⟨u.val * n + v.val, by
    have hu := u.isLt
    have hv := v.isLt
    have hmul : (u.val + 1) * n ≤ n * n := Nat.mul_le_mul_right n (by omega)
    rw [Nat.add_mul, Nat.one_mul] at hmul
    omega⟩

theorem pairIdx_inj {n : Nat} {u₁ v₁ u₂ v₂ : Fin n}
    (h : pairIdx u₁ v₁ = pairIdx u₂ v₂) : u₁ = u₂ ∧ v₁ = v₂ := by
  have hval : u₁.val * n + v₁.val = u₂.val * n + v₂.val := congrArg Fin.val h
  have hv1 := v₁.isLt
  have hv2 := v₂.isLt
  have hn : n > 0 := by omega
  have hq : u₁.val = u₂.val := by
    have h1 : (u₁.val * n + v₁.val) / n = u₁.val := by
      rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt hv1, Nat.add_zero]
    have h2 : (u₂.val * n + v₂.val) / n = u₂.val := by
      rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt hv2, Nat.add_zero]
    rw [← h1, ← h2, hval]
  have hr : v₁.val = v₂.val := by
    rw [hq] at hval; omega
  exact ⟨Fin.ext hq, Fin.ext hr⟩

/-- Symmetric prime assigned to unordered pair {u, v}. -/
def pairPrime {n : Nat} (ps : Fin (n * n) → Nat) (u v : Fin n) : Nat :=
  if u.val < v.val then ps (pairIdx u v) else ps (pairIdx v u)

theorem pairPrime_symm {n : Nat} (ps : Fin (n * n) → Nat) (u v : Fin n) :
    pairPrime ps u v = pairPrime ps v u := by
  dsimp [pairPrime]
  by_cases h1 : u.val < v.val
  · have h2 : ¬ (v.val < u.val) := by omega
    simp [h1, h2]
  · by_cases h2 : v.val < u.val
    · simp [h1, h2]
    · have heq : u = v := Fin.ext (by omega)
      subst heq; simp

theorem pairPrime_eq_iff {n : Nat} {ps : Fin (n * n) → Nat}
    (hinj : ∀ i j, ps i = ps j → i = j) {u₁ v₁ u₂ v₂ : Fin n}
    (h : pairPrime ps u₁ v₁ = pairPrime ps u₂ v₂) :
    (u₁ = u₂ ∧ v₁ = v₂) ∨ (u₁ = v₂ ∧ v₁ = u₂) := by
  dsimp [pairPrime] at h
  split at h <;> split at h
  · exact Or.inl (pairIdx_inj (hinj _ _ h))
  · rcases pairIdx_inj (hinj _ _ h) with ⟨h1, h2⟩
    exact Or.inr ⟨h1, h2⟩
  · rcases pairIdx_inj (hinj _ _ h) with ⟨h1, h2⟩
    exact Or.inr ⟨h2, h1⟩
  · rcases pairIdx_inj (hinj _ _ h) with ⟨h1, h2⟩
    exact Or.inl ⟨h2, h1⟩

/-- Helper: if a prime q divides listProd ms, then q divides some m ∈ ms. -/
theorem prime_dvd_listProd {q : Nat} (hq : IsPrime q) : ∀ {ms : List Nat},
    q ∣ listProd ms → ∃ m ∈ ms, q ∣ m
  | [], h => by
    have : q = 1 := Nat.dvd_one.mp h
    have := hq.1; omega
  | m :: ms, h => by
    simp only [listProd] at h
    rcases prime_dvd_mul hq h with hm | hms
    · exact ⟨m, List.Mem.head ms, hm⟩
    · rcases prime_dvd_listProd hq hms with ⟨x, hx, hqx⟩
      exact ⟨x, List.Mem.tail m hx, hqx⟩

/-- Helper: if q is prime and q ∣ m where m is prime, then q = m. -/
theorem prime_eq_of_dvd {q m : Nat} (hq : IsPrime q) (hm : IsPrime m) (hd : q ∣ m) : q = m := by
  rcases hm.2 q hd with h1 | h2
  · have := hq.1; omega
  · exact h2

/-- Helper: if a list has no element equal to q, and all elements are primes, then gcd q (listProd ms) = 1. -/
theorem coprime_listProd_of_primes {q : Nat} (hq : IsPrime q) {ms : List Nat}
    (hall : ∀ m ∈ ms, IsPrime m ∧ m ≠ q) : Nat.gcd q (listProd ms) = 1 := by
  apply coprime_listProd
  intro m hm
  rcases hall m hm with ⟨hm_p, hm_ne⟩
  exact prime_ne_coprime hq hm_p hm_ne.symm

/-- Non-edge prime product for vertex v in graph G: ∏_{w ≠ v, ¬ G.adj v w} pairPrime ps v w. -/
noncomputable def neList {n : Nat} (G : SimpleGraph n) (v : Fin n) : List (Fin n) :=
  letI := Classical.propDecidable
  (List.finRange n).filter (fun w => decide (w ≠ v ∧ ¬ G.adj v w))

noncomputable def neProd {n : Nat} (G : SimpleGraph n) (ps : Fin (n * n) → Nat) (v : Fin n) : Nat :=
  listProd ((neList G v).map (fun w => pairPrime ps v w))

theorem mem_neList {n : Nat} (G : SimpleGraph n) (v w : Fin n) :
    w ∈ neList G v ↔ w ≠ v ∧ ¬ G.adj v w := by
  dsimp [neList]
  simp [List.mem_finRange]

theorem neProd_pos {n : Nat} (G : SimpleGraph n) {ps : Fin (n * n) → Nat}
    (hprime : ∀ i, IsPrime (ps i)) (v : Fin n) : neProd G ps v > 0 := by
  apply listProd_pos
  intro m hm
  rw [List.mem_map] at hm
  rcases hm with ⟨w, _, rfl⟩
  dsimp [pairPrime]
  split
  · have := (hprime (pairIdx v w)).1; omega
  · have := (hprime (pairIdx w v)).1; omega

theorem pairPrime_isPrime {n : Nat} {ps : Fin (n * n) → Nat}
    (hprime : ∀ i, IsPrime (ps i)) (u v : Fin n) : IsPrime (pairPrime ps u v) := by
  dsimp [pairPrime]
  split <;> exact hprime _

theorem pairPrime_gt {n : Nat} {ps : Fin (n * n) → Nat} {B : Nat}
    (hgt : ∀ i, ps i > B) (u v : Fin n) : pairPrime ps u v > B := by
  dsimp [pairPrime]
  split <;> exact hgt _

/-- Every prime dividing neProd G ps v is pairPrime ps v w for some w ≠ v with ¬ G.adj v w. -/
theorem prime_dvd_neProd {n : Nat} (G : SimpleGraph n) {ps : Fin (n * n) → Nat}
    (hprime : ∀ i, IsPrime (ps i)) {v : Fin n} {q : Nat} (hq : IsPrime q)
    (hd : q ∣ neProd G ps v) :
    ∃ w : Fin n, w ≠ v ∧ ¬ G.adj v w ∧ q = pairPrime ps v w := by
  rcases prime_dvd_listProd hq hd with ⟨m, hm, hqm⟩
  rw [List.mem_map] at hm
  rcases hm with ⟨w, hw, rfl⟩
  rcases (mem_neList G v w).mp hw with ⟨hwne, hwnadj⟩
  exact ⟨w, hwne, hwnadj, prime_eq_of_dvd hq (pairPrime_isPrime hprime v w) hqm⟩

/-- Helper: a prime q occurs at most once in a nodup list of primes, so q^2 ∤ listProd. -/
theorem not_sq_dvd_listProd_nodup {q : Nat} (hq : IsPrime q) :
    ∀ {ms : List Nat}, ms.Nodup → (∀ m ∈ ms, IsPrime m) → ¬ (q * q ∣ listProd ms)
  | [], _, _, h => by
    have h1 : q * q = 1 := Nat.dvd_one.mp h
    have hge : q * q ≥ 2 * 2 := Nat.mul_le_mul hq.1 hq.1
    omega
  | m :: ms, hnd, hall, h => by
    rw [List.nodup_cons] at hnd
    simp only [listProd] at h
    by_cases hqm : q = m
    · subst hqm
      -- q * q ∣ q * listProd ms ⇒ q ∣ listProd ms
      have hq_dvd_ms : q ∣ listProd ms := by
        rcases h with ⟨k, hk⟩
        refine ⟨k, ?_⟩
        have hq_pos : q > 0 := by have := hq.1; omega
        have : q * listProd ms = q * (q * k) := by rw [hk, Nat.mul_assoc]
        exact Nat.eq_of_mul_eq_mul_left hq_pos this
      rcases prime_dvd_listProd hq hq_dvd_ms with ⟨x, hx, hqx⟩
      have heq : q = x := prime_eq_of_dvd hq (hall x (List.Mem.tail q hx)) hqx
      exact hnd.1 (heq ▸ hx)
    · have hcop1 : Nat.gcd q m = 1 := prime_ne_coprime hq (hall m (List.Mem.head ms)) hqm
      have hcop2 : Nat.gcd (q * q) m = 1 := coprime_mul_left hcop1 hcop1
      have hqq_ms : q * q ∣ listProd ms := coprime_dvd_of_dvd_mul_left hcop2 h
      exact not_sq_dvd_listProd_nodup hq hnd.2 (fun x hx => hall x (List.Mem.tail m hx)) hqq_ms

theorem nodup_map_inj {α β : Type} {f : α → β} {l : List α}
    (hnd : l.Nodup) (hinj : ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) : (l.map f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a as ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hnd.2 (fun x hx y hy => hinj x (List.Mem.tail a hx) y (List.Mem.tail a hy))⟩
    intro hmem
    rw [List.mem_map] at hmem
    rcases hmem with ⟨b, hb, hfb⟩
    have hab : b = a := hinj b (List.Mem.tail a hb) a (List.Mem.head as) hfb
    exact hnd.1 (hab ▸ hb)

/-- Key GCD Lemma for neProd:
    For u ≠ v:
      - if G.adj u v, then gcd(neProd u, neProd v) = 1;
      - if ¬ G.adj u v, then gcd(neProd u, neProd v) = pairPrime ps u v. -/
theorem gcd_neProd_adj {n : Nat} (G : SimpleGraph n) {ps : Fin (n * n) → Nat}
    (hprime : ∀ i, IsPrime (ps i)) (hinj : ∀ i j, ps i = ps j → i = j)
    {u v : Fin n} (hne : u ≠ v) (hadj : G.adj u v) :
    Nat.gcd (neProd G ps u) (neProd G ps v) = 1 := by
  apply Classical.byContradiction
  intro hne1
  have hg_pos : Nat.gcd (neProd G ps u) (neProd G ps v) ≥ 1 :=
    Nat.gcd_pos_of_pos_left _ (neProd_pos G hprime u)
  have hg_ge2 : Nat.gcd (neProd G ps u) (neProd G ps v) ≥ 2 := by omega
  rcases exists_prime_dvd _ hg_ge2 with ⟨q, hqp, hqd⟩
  have hqu : q ∣ neProd G ps u := Nat.dvd_trans hqd (Nat.gcd_dvd_left _ _)
  have hqv : q ∣ neProd G ps v := Nat.dvd_trans hqd (Nat.gcd_dvd_right _ _)
  rcases prime_dvd_neProd G hprime hqp hqu with ⟨w₁, hw₁ne, hw₁nadj, hq1⟩
  rcases prime_dvd_neProd G hprime hqp hqv with ⟨w₂, hw₂ne, hw₂nadj, hq2⟩
  have heq : pairPrime ps u w₁ = pairPrime ps v w₂ := hq1.symm.trans hq2
  rcases pairPrime_eq_iff hinj heq with ⟨huv, _⟩ | ⟨huw2, hw1v⟩
  · exact hne huv
  · subst hw1v; exact hw₁nadj hadj

theorem gcd_neProd_nonadj {n : Nat} (G : SimpleGraph n) {ps : Fin (n * n) → Nat}
    (hprime : ∀ i, IsPrime (ps i)) (hinj : ∀ i j, ps i = ps j → i = j)
    {u v : Fin n} (hne : u ≠ v) (hnadj : ¬ G.adj u v) :
    Nat.gcd (neProd G ps u) (neProd G ps v) = pairPrime ps u v := by
  let q := pairPrime ps u v
  have hqp : IsPrime q := pairPrime_isPrime hprime u v
  have hqu : q ∣ neProd G ps u := by
    apply dvd_listProd
    rw [List.mem_map]
    exact ⟨v, (mem_neList G u v).mpr ⟨hne.symm, hnadj⟩, rfl⟩
  have hqv : q ∣ neProd G ps v := by
    apply dvd_listProd
    rw [List.mem_map]
    exact ⟨u, (mem_neList G v u).mpr ⟨hne, fun h => hnadj (G.symm v u h)⟩,
      pairPrime_symm ps v u⟩
  have hqg : q ∣ Nat.gcd (neProd G ps u) (neProd G ps v) := Nat.dvd_gcd hqu hqv
  rcases hqg with ⟨m, hm⟩
  have hm_pos : m ≥ 1 := by
    have hg_pos : Nat.gcd (neProd G ps u) (neProd G ps v) ≥ 1 :=
      Nat.gcd_pos_of_pos_left _ (neProd_pos G hprime u)
    cases m with
    | zero => rw [Nat.mul_zero] at hm; omega
    | succ _ => omega
  have hm1 : m = 1 := by
    apply Classical.byContradiction
    intro hm_ne1
    have hm_ge2 : m ≥ 2 := by omega
    rcases exists_prime_dvd m hm_ge2 with ⟨r, hrp, hrm⟩
    have hr_dvd_g : r ∣ Nat.gcd (neProd G ps u) (neProd G ps v) :=
      Nat.dvd_trans hrm ⟨q, by rw [hm, Nat.mul_comm]⟩
    have hru : r ∣ neProd G ps u := Nat.dvd_trans hr_dvd_g (Nat.gcd_dvd_left _ _)
    have hrv : r ∣ neProd G ps v := Nat.dvd_trans hr_dvd_g (Nat.gcd_dvd_right _ _)
    rcases prime_dvd_neProd G hprime hrp hru with ⟨w₁, hw₁ne, hw₁nadj, hr1⟩
    rcases prime_dvd_neProd G hprime hrp hrv with ⟨w₂, hw₂ne, hw₂nadj, hr2⟩
    have heq : pairPrime ps u w₁ = pairPrime ps v w₂ := hr1.symm.trans hr2
    rcases pairPrime_eq_iff hinj heq with ⟨huv, _⟩ | ⟨huw2, hw1v⟩
    · exact hne huv
    · -- So r = pairPrime ps u v = q, hence q * q ∣ neProd G ps u, contradicting nodup!
      have hrq : r = q := by rw [hr1, hw1v]
      have hqm_dvd : q ∣ m := hrq ▸ hrm
      have hqq_g : q * q ∣ Nat.gcd (neProd G ps u) (neProd G ps v) := by
        rcases hqm_dvd with ⟨t, ht⟩
        exact ⟨t, by rw [hm, ht, Nat.mul_assoc]⟩
      have hqq_u : q * q ∣ neProd G ps u := Nat.dvd_trans hqq_g (Nat.gcd_dvd_left _ _)
      have hnd_u : ((neList G u).map (fun w => pairPrime ps u w)).Nodup := by
        apply nodup_map_inj (nodup_filter _ (List.nodup_finRange n))
        intro x hx y hy hxy
        rcases pairPrime_eq_iff hinj hxy with ⟨_, hxy'⟩ | ⟨huy, hxu⟩
        · exact hxy'
        · exfalso; exact ((mem_neList G u x).mp hx).1 hxu
      exact not_sq_dvd_listProd_nodup hqp hnd_u
        (fun x hx => by
          rw [List.mem_map] at hx; rcases hx with ⟨w, _, rfl⟩
          exact pairPrime_isPrime hprime u w) hqq_u
  rw [hm, hm1, Nat.mul_one]

/-- Construct CRT start days s v satisfying s u ≡ 0 (mod q_{u,v}) and s v ≡ 1 (mod q_{u,v})
    for every non-edge u < v, plus an optional congruence s v ≡ c0 v (mod M0) if M0 is coprime to all ps. -/
theorem exists_crt_starts {n : Nat} (G : SimpleGraph n) {ps : Fin (n * n) → Nat}
    (hprime : ∀ i, IsPrime (ps i)) (hinj : ∀ i j, ps i = ps j → i = j)
    (M0 : Nat) (hM0_cop : ∀ i, Nat.gcd M0 (ps i) = 1) (c0 : Fin n → Int) :
    ∃ s : Fin n → Int,
      (∀ v : Fin n, (M0 : Int) ∣ (s v - c0 v)) ∧
      (∀ u v : Fin n, u ≠ v → ¬ G.adj u v →
        ¬ (((pairPrime ps u v : Nat) : Int) ∣ (s u - s v))) := by
  have hs_ex : ∀ v : Fin n, ∃ sv : Int,
      ((M0 : Int) ∣ (sv - c0 v)) ∧
      (∀ w ∈ neList G v, ((pairPrime ps v w : Nat) : Int) ∣ (sv - if v.val < w.val then 0 else 1)) := by
    intro v
    let pairs : List (Nat × Int) :=
      (M0, c0 v) :: (neList G v).map (fun w => (pairPrime ps v w, if v.val < w.val then 0 else 1))
    have hnd_ne : (neList G v).Nodup := nodup_filter _ (List.nodup_finRange n)
    have hcop : ∀ (i j : Nat) (hi : i < pairs.length) (hj : j < pairs.length),
        i ≠ j → Nat.gcd pairs[i].1 pairs[j].1 = 1 := by
      intro i j hi hj hne
      cases i with
      | zero =>
        cases j with
        | zero => exact False.elim (hne rfl)
        | succ j' =>
          have hj' : j' < (neList G v).length := by simpa [pairs] using hj
          simp only [pairs, List.getElem_cons_zero, List.getElem_cons_succ, List.getElem_map]
          dsimp [pairPrime]
          split <;> exact hM0_cop _
      | succ i' =>
        cases j with
        | zero =>
          have hi' : i' < (neList G v).length := by simpa [pairs] using hi
          simp only [pairs, List.getElem_cons_zero, List.getElem_cons_succ, List.getElem_map]
          rw [Nat.gcd_comm]
          dsimp [pairPrime]
          split <;> exact hM0_cop _
        | succ j' =>
          have hi' : i' < (neList G v).length := by simpa [pairs] using hi
          have hj' : j' < (neList G v).length := by simpa [pairs] using hj
          simp only [pairs, List.getElem_cons_succ, List.getElem_map]
          apply prime_ne_coprime (pairPrime_isPrime hprime v _) (pairPrime_isPrime hprime v _)
          intro heq
          rcases pairPrime_eq_iff hinj heq with ⟨_, hw⟩ | ⟨hvw, _⟩
          · exact nodup_getElem_ne hnd_ne i' j' hi' hj' (by omega) hw
          · exact ((mem_neList G v _).mp (List.getElem_mem hj')).1 hvw.symm
    rcases crt_list pairs hcop with ⟨sv, hsv⟩
    refine ⟨sv, ?_, ?_⟩
    · have h0 := hsv 0 (by simp [pairs])
      simpa [pairs] using h0
    · intro w hw
      rcases List.getElem_of_mem hw with ⟨i, hi, heq⟩
      have hsi := hsv (i + 1) (by simp [pairs]; omega)
      simp only [pairs, List.getElem_cons_succ, List.getElem_map, heq] at hsi
      exact hsi
  let s : Fin n → Int := fun v => Classical.choose (hs_ex v)
  have hs_spec : ∀ v : Fin n,
      ((M0 : Int) ∣ (s v - c0 v)) ∧
      (∀ w ∈ neList G v, ((pairPrime ps v w : Nat) : Int) ∣ (s v - if v.val < w.val then 0 else 1)) :=
    fun v => Classical.choose_spec (hs_ex v)
  refine ⟨s, fun v => (hs_spec v).1, ?_⟩
  intro u v hne hnadj hdvd
  have hqp : IsPrime (pairPrime ps u v) := pairPrime_isPrime hprime u v
  have hmem_uv : v ∈ neList G u := (mem_neList G u v).mpr ⟨hne.symm, hnadj⟩
  have hmem_vu : u ∈ neList G v := (mem_neList G v u).mpr ⟨hne, fun h => hnadj (G.symm v u h)⟩
  have hsu := (hs_spec u).2 v hmem_uv
  have hsv := (hs_spec v).2 u hmem_vu
  rw [pairPrime_symm ps v u] at hsv
  by_cases hlt : u.val < v.val
  · have hnotlt : ¬ (v.val < u.val) := by omega
    simp only [hlt, hnotlt, ↓reduceIte] at hsu hsv
    have h1 : ((pairPrime ps u v : Nat) : Int) ∣ (1 : Int) := by
      have hcomb := Int.dvd_add (Int.dvd_sub hsu hdvd) (Int.dvd_neg.mpr hsv)
      have heq : s u - 0 - (s u - s v) + -(s v - 1) = 1 := by omega
      rw [heq] at hcomb
      exact hcomb
    have : pairPrime ps u v = 1 := Nat.dvd_one.mp (Int.ofNat_dvd.mp h1)
    have := hqp.1; omega
  · have hgt : v.val < u.val := by
      have : u.val ≠ v.val := fun hv => hne (Fin.ext hv)
      omega
    simp only [hlt, hgt, ↓reduceIte] at hsu hsv
    have h1 : ((pairPrime ps u v : Nat) : Int) ∣ (1 : Int) := by
      have hcomb := Int.dvd_sub (Int.dvd_add hdvd hsv) hsu
      have heq : s u - s v + (s v - 0) - (s u - 1) = 1 := by omega
      rw [heq] at hcomb
      exact hcomb
    have : pairPrime ps u v = 1 := Nat.dvd_one.mp (Int.ofNat_dvd.mp h1)
    have := hqp.1; omega

/-- MAIN THEOREM B (Version 1 is W[1]-hard — hence W[1]-complete with Main Theorem A):
    For every simple graph G on n vertices, there exist positive periods p : Fin n → Nat
    such that for every k, G has a k-independent set iff (p, k) is a YES-instance of Version 1. -/
theorem indepSet_iff_version1 (n : Nat) (G : SimpleGraph n) :
    ∃ p : Fin n → Nat, (∀ v, p v > 0) ∧
      ∀ k : Nat, HasKIndepSet n G k ↔ Version1Yes n p k := by
  rcases exists_distinct_primes 1 (n * n) with ⟨ps, hps, hinj⟩
  have hprime : ∀ i, IsPrime (ps i) := fun i => (hps i).2
  refine ⟨neProd G ps, fun v => neProd_pos G hprime v, ?_⟩
  intro k
  constructor
  · rintro ⟨f, hfinj, hind⟩
    rcases exists_crt_starts G hprime hinj 1 (fun _ => Nat.gcd_one_left _) (fun _ => 0)
      with ⟨s, _, hne_nd⟩
    refine ⟨f, fun a => s (f a), hfinj, ?_⟩
    intro a b hab
    rw [periodicDisjoint_iff_not_gcd_dvd _ _ _ _ (neProd_pos G hprime _) (neProd_pos G hprime _)]
    have hfne : f a ≠ f b := fun h => hab (hfinj a b h)
    have hfnadj : ¬ G.adj (f a) (f b) := hind a b hab
    rw [gcd_neProd_nonadj G hprime hinj hfne hfnadj]
    exact hne_nd (f a) (f b) hfne hfnadj
  · rintro ⟨idx, s, hinj_idx, hdisj⟩
    refine ⟨idx, hinj_idx, ?_⟩
    intro a b hab hadj
    have hne : idx a ≠ idx b := fun h => hab (hinj_idx a b h)
    have hnd := (periodicDisjoint_iff_not_gcd_dvd _ _ _ _
      (neProd_pos G hprime _) (neProd_pos G hprime _)).mp (hdisj a b hab)
    rw [gcd_neProd_adj G hprime hinj hne hadj] at hnd
    exact hnd (Int.one_dvd _)

/-- MAIN THEOREM C (Version 3 WITH given start days is para-NP-complete; NOT in W[1] unless P = NP):
    For every simple graph G on n vertices, there exist positive periods p and start days s
    whose conflict graph is identically G, so for every k' (in particular k' = 3),
    G is k'-colorable iff (p, s, k') is a YES-instance of Version 3 with given start days. -/
theorem coloring_iff_version3_given (n : Nat) (G : SimpleGraph n) :
    ∃ (p : Fin n → Nat) (s : Fin n → Int), (∀ v, p v > 0) ∧
      (∀ u v : Fin n, u ≠ v → (PeriodicDisjoint (s u) (p u) (s v) (p v) ↔ ¬ G.adj u v)) ∧
      (∀ k' : Nat, IsKColorable n G k' ↔ Version3GivenYes n p s k') := by
  rcases exists_distinct_primes 1 (n * n) with ⟨ps, hps, hinj⟩
  have hprime : ∀ i, IsPrime (ps i) := fun i => (hps i).2
  rcases exists_crt_starts G hprime hinj 1 (fun _ => Nat.gcd_one_left _) (fun _ => 0)
    with ⟨s, _, hne_nd⟩
  have hconf : ∀ u v : Fin n, u ≠ v →
      (PeriodicDisjoint (s u) (neProd G ps u) (s v) (neProd G ps v) ↔ ¬ G.adj u v) := by
    intro u v hne
    rw [periodicDisjoint_iff_not_gcd_dvd _ _ _ _ (neProd_pos G hprime u) (neProd_pos G hprime v)]
    constructor
    · intro hnd hadj
      rw [gcd_neProd_adj G hprime hinj hne hadj] at hnd
      exact hnd (Int.one_dvd _)
    · intro hnadj
      rw [gcd_neProd_nonadj G hprime hinj hne hnadj]
      exact hne_nd u v hne hnadj
  refine ⟨neProd G ps, s, fun v => neProd_pos G hprime v, hconf, ?_⟩
  intro k'
  constructor
  · rintro ⟨col, hcol⟩
    refine ⟨col, ?_⟩
    intro i j hij hceq
    exact (hconf i j hij).mpr (fun hadj => hcol i j hadj hceq)
  · rintro ⟨car, hcar⟩
    refine ⟨car, ?_⟩
    intro u v hadj hceq
    have hne : u ≠ v := fun h => G.loopless u (h ▸ hadj)
    exact (hconf u v hne).mp (hcar u v hne hceq) hadj

/-- MAIN THEOREM D (Version 3 WITHOUT given start days is para-NP-complete already for k' = 1;
    NOT in W[1] unless P = NP):
    For every simple graph G on n vertices, there exist positive periods p : Fin n → Nat
    such that for every k' (in particular k' = 1, giving 3-Coloring),
    G is (3 * k')-colorable iff (p, k') is a YES-instance of Version 3 without start days. -/
theorem coloring3k_iff_version3_free (n : Nat) (G : SimpleGraph n) :
    ∃ p : Fin n → Nat, (∀ v, p v > 0) ∧
      ∀ k' : Nat, IsKColorable n G (3 * k') ↔ Version3FreeYes n p k' := by
  rcases exists_distinct_primes 3 (n * n) with ⟨ps, hps, hinj⟩
  have hprime : ∀ i, IsPrime (ps i) := fun i => (hps i).2
  have hgt3 : ∀ i, ps i > 3 := fun i => (hps i).1
  have hprime3 : IsPrime 3 := by
    refine ⟨by omega, ?_⟩
    intro d hd
    have hd_le : d ≤ 3 := Nat.le_of_dvd (by omega) hd
    have hd_pos : d > 0 := by
      rcases hd with ⟨t, ht⟩
      cases d with
      | zero => simp at ht
      | succ _ => exact Nat.succ_pos _
    match d with
    | 1 => exact Or.inl rfl
    | 2 =>
      rcases hd with ⟨t, ht⟩; omega
    | 3 => exact Or.inr rfl
  have h3_cop : ∀ i, Nat.gcd 3 (ps i) = 1 := fun i =>
    prime_ne_coprime hprime3 (hprime i) (by have := hgt3 i; omega)
  let p : Fin n → Nat := fun v => 3 * neProd G ps v
  have hp_pos : ∀ v, p v > 0 := fun v => Nat.mul_pos (by omega) (neProd_pos G hprime v)
  refine ⟨p, hp_pos, ?_⟩
  intro k'
  constructor
  · rintro ⟨col, hcol⟩
    let c0 : Fin n → Int := fun v => ((col v).val % 3 : Int)
    let car : Fin n → Fin k' := fun v =>
      ⟨(col v).val / 3, by
        have hlt := (col v).isLt
        omega⟩
    rcases exists_crt_starts G hprime hinj 3 h3_cop c0 with ⟨s, hs3, hne_nd⟩
    refine ⟨s, car, ?_⟩
    intro i j hij hcareq
    rw [periodicDisjoint_iff_not_gcd_dvd _ _ _ _ (hp_pos i) (hp_pos j)]
    dsimp [p]
    rw [Nat.gcd_mul_left]
    by_cases hadj : G.adj i j
    · rw [gcd_neProd_adj G hprime hinj hij hadj, Nat.mul_one]
      intro hdvd3
      -- s i - s j divisible by 3 ⇒ c0 i ≡ c0 j (mod 3) ⇒ (col i).val % 3 = (col j).val % 3
      have h3i := hs3 i
      have h3j := hs3 j
      have h3c : (3 : Int) ∣ (c0 i - c0 j) := by
        have h1 := Int.dvd_add (Int.dvd_sub hdvd3 h3i) h3j
        have heq : s i - s j - (s i - c0 i) + (s j - c0 j) = c0 i - c0 j := by omega
        rw [heq] at h1
        exact h1
      have hmod_eq : (col i).val % 3 = (col j).val % 3 := by
        apply Classical.byContradiction
        intro hne_m
        have hne_z : c0 i - c0 j ≠ 0 := by dsimp [c0]; omega
        have hlt3 : (c0 i - c0 j).natAbs < 3 := by dsimp [c0]; omega
        exact not_dvd_of_lt_pos hne_z hlt3 h3c
      have hdiv_eq : (col i).val / 3 = (col j).val / 3 := congrArg Fin.val hcareq
      have hcol_eq : col i = col j := Fin.ext (by omega)
      exact hcol i j hadj hcol_eq
    · rw [gcd_neProd_nonadj G hprime hinj hij hadj]
      intro hdvd
      have hq_dvd : ((pairPrime ps i j : Nat) : Int) ∣ (s i - s j) :=
        Int.dvd_trans (Int.ofNat_dvd.mpr (Nat.dvd_mul_left _ 3)) hdvd
      exact hne_nd i j hij hadj hq_dvd
  · rintro ⟨s, car, hcar⟩
    let col : Fin n → Fin (3 * k') := fun v =>
      ⟨3 * (car v).val + (s v % 3).toNat, by
        have hcv := (car v).isLt
        have hm1 : 0 ≤ s v % 3 := Int.emod_nonneg (s v) (by omega)
        have hm2 : s v % 3 < 3 := Int.emod_lt_of_pos (s v) (by omega)
        omega⟩
    refine ⟨col, ?_⟩
    intro u v hadj hcoleq
    have hne : u ≠ v := fun h => G.loopless u (h ▸ hadj)
    have hval : 3 * (car u).val + (s u % 3).toNat = 3 * (car v).val + (s v % 3).toNat :=
      congrArg Fin.val hcoleq
    have hmu1 : 0 ≤ s u % 3 := Int.emod_nonneg (s u) (by omega)
    have hmu2 : s u % 3 < 3 := Int.emod_lt_of_pos (s u) (by omega)
    have hmv1 : 0 ≤ s v % 3 := Int.emod_nonneg (s v) (by omega)
    have hmv2 : s v % 3 < 3 := Int.emod_lt_of_pos (s v) (by omega)
    have hcareq : car u = car v := Fin.ext (by omega)
    have hmodeq : s u % 3 = s v % 3 := by omega
    have hdisj := hcar u v hne hcareq
    rw [periodicDisjoint_iff_not_gcd_dvd _ _ _ _ (hp_pos u) (hp_pos v)] at hdisj
    dsimp [p] at hdisj
    rw [Nat.gcd_mul_left, gcd_neProd_adj G hprime hinj hne hadj, Nat.mul_one] at hdisj
    apply hdisj
    refine ⟨s u / 3 - s v / 3, ?_⟩
    have hdu := Int.emod_def (s u) 3
    have hdv := Int.emod_def (s v) 3
    rw [Int.mul_sub]
    omega

/-- Corollary for k' = 1: 3-Coloring reduces directly to 1-car Version 3 without start days. -/
theorem threeColoring_iff_version3_free_one_car (n : Nat) (G : SimpleGraph n) :
    ∃ p : Fin n → Nat, (∀ v, p v > 0) ∧
      (IsKColorable n G 3 ↔ Version3FreeYes n p 1) := by
  rcases coloring3k_iff_version3_free n G with ⟨p, hp, hiff⟩
  exact ⟨p, hp, hiff 1⟩

end PeriodicScheduling

-- Axiom audit for all main theorems (must use ONLY standard axioms)
#print axioms PeriodicScheduling.periodicDisjoint_iff_not_gcd_dvd
#print axioms PeriodicScheduling.qadic_compress
#print axioms PeriodicScheduling.stripSmallPrimes_gt_one_iff
#print axioms PeriodicScheduling.version1_iff_kclique
#print axioms PeriodicScheduling.indepSet_iff_version1
#print axioms PeriodicScheduling.coloring_iff_version3_given
#print axioms PeriodicScheduling.coloring3k_iff_version3_free
#print axioms PeriodicScheduling.threeColoring_iff_version3_free_one_car
