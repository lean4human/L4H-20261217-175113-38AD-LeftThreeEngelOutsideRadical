import Mathlib

namespace EngelLifting

private theorem cubic_expansion {R : Type*} [Ring R] (d : R) (cube : d ^ 3 = 0) (n : ℕ) :
    ∃ c : ℕ, (1 + d) ^ n = 1 + (n : R) * d + (c : R) * d ^ 2 ∧ 2 * c + n = n ^ 2 := by
  have vanish : d ^ 2 * d = 0 := by rw [← pow_succ, cube]
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨c, expansion, coefficient⟩ := ih
    refine ⟨n + c, ?_, by nlinarith⟩
    calc
      _ = (1 + (n : R) * d + (c : R) * d ^ 2) * (1 + d) := by rw [pow_succ, expansion]
      _ = 1 + ((n : R) + 1) * d + ((n : R) + c) * d ^ 2 + c * (d ^ 2 * d) := by
        noncomm_ring
      _ = _ := by simp [vanish]

private theorem cubic_period_coefficients {R : Type*} [Ring R]
    (d : R) (cube : d ^ 3 = 0) (m : ℕ) (period : (1 + d) ^ m = 1) :
    ∃ c : ℕ, (m : R) * d + (c : R) * d ^ 2 = 0 ∧
      (m : R) * d ^ 2 = 0 ∧ 2 * c + m = m ^ 2 := by
  obtain ⟨c, expansion, coefficient⟩ := cubic_expansion d cube m
  have sumZero : (m : R) * d + (c : R) * d ^ 2 = 0 := by
    apply add_left_cancel (a := (1 : R))
    calc
      _ = (1 + d) ^ m := by rw [expansion, add_assoc]
      _ = _ := by simp [period]
  have squareZero : (m : R) * d ^ 2 = 0 := by
    have product := congrArg (· * d) sumZero
    simp only [add_mul, zero_mul, mul_assoc, ← pow_succ, cube, mul_zero, add_zero] at product
    simpa [pow_two] using product
  exact ⟨c, sumZero, squareZero, coefficient⟩

theorem square_period_annihilates_cubic_difference {R : Type*} [Ring R]
    (d : R) (cube : d ^ 3 = 0) (m : ℕ) (period : (1 + d) ^ m = 1) :
    ((m : R) ^ 2) * d = 0 := by
  obtain ⟨c, sumZero, squareZero, _⟩ := cubic_period_coefficients d cube m period
  have castCommute : (m : R) * c = (c : R) * m := (Nat.cast_commute m (c : R)).eq
  have scaled := congrArg ((m : R) * ·) sumZero
  calc
    ((m : R) ^ 2) * d = (m : R) * ((m : R) * d + (c : R) * d ^ 2) := by
      rw [mul_add, ← mul_assoc _ (c : R), castCommute, mul_assoc _ (m : R), squareZero,
        mul_zero, add_zero, pow_two, mul_assoc]
    _ = 0 := scaled.trans (mul_zero _)

theorem twice_period_annihilates_cubic_difference {R : Type*} [Ring R]
    (d : R) (cube : d ^ 3 = 0) (m : ℕ) (period : (1 + d) ^ m = 1) :
    ((2 * m : ℕ) : R) * d = 0 := by
  obtain ⟨c, sumZero, squareZero, coefficient⟩ := cubic_period_coefficients d cube m period
  have coefficientInRing : (2 : R) * (c : R) + (m : R) = (m : R) ^ 2 := by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      using congrArg (fun n : ℕ => (n : R)) coefficient
  have coefficientZero : ((2 : R) * (c : R)) * d ^ 2 = 0 := by
    rw [eq_sub_of_add_eq coefficientInRing, sub_mul, pow_two, mul_assoc, squareZero,
      mul_zero, sub_self]
  have scaled := congrArg ((2 : R) * ·) sumZero
  simpa only [mul_add, ← mul_assoc, coefficientZero, add_zero, mul_zero, Nat.cast_mul,
    Nat.cast_ofNat] using scaled

theorem period_annihilates_cubic_difference_of_odd {R : Type*} [Ring R]
    (d : R) (cube : d ^ 3 = 0) (m : ℕ) (period : (1 + d) ^ m = 1) (odd : Odd m) :
    (m : R) * d = 0 := by
  have twice := twice_period_annihilates_cubic_difference d cube m period
  have square := square_period_annihilates_cubic_difference d cube m period
  obtain ⟨k, mk⟩ := odd
  have equality : m ^ 2 = k * (2 * m) + m := by nlinarith
  have castEquality : (m : R) ^ 2 = (k : R) * ((2 * m : ℕ) : R) + (m : R) := by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow]
      using congrArg (fun n : ℕ => (n : R)) equality
  rw [castEquality, add_mul, mul_assoc, twice, mul_zero, zero_add] at square
  exact square

theorem period_square_annihilates_displacement {M : Type*} [AddCommGroup M]
    (f : AddMonoid.End M) (cube : (f - 1) ^ 3 = 0)
    (m : ℕ) (period : f ^ m = 1) (x : M) :
    (m ^ 2) • (f x - x) = 0 := by
  have written : 1 + (f - 1) = f := by abel
  have annihilate := square_period_annihilates_cubic_difference (f - 1) cube m
    (by rw [written, period])
  have evaluated := congrArg (fun g : AddMonoid.End M => g x) annihilate
  rw [← Nat.cast_pow] at evaluated
  change (m ^ 2) • (f - 1) x = 0
  simpa [nsmul_eq_mul, pow_two, mul_nsmul] using evaluated

theorem twice_period_annihilates_displacement {M : Type*} [AddCommGroup M]
    (f : AddMonoid.End M) (cube : (f - 1) ^ 3 = 0)
    (m : ℕ) (period : f ^ m = 1) (x : M) :
    (2 * m) • (f x - x) = 0 := by
  have written : 1 + (f - 1) = f := by abel
  have annihilate := twice_period_annihilates_cubic_difference (f - 1) cube m
    (by rw [written, period])
  have evaluated := congrArg (fun g : AddMonoid.End M => g x) annihilate
  change (2 * m) • (f - 1) x = 0
  have twoTimes : (2 : ℕ) • (m • (f - 1) x) = 0 := by
    simpa [nsmul_eq_mul] using evaluated
  rw [Nat.mul_comm 2 m]
  exact (mul_nsmul ((f - 1) x) m (2 : ℕ)).trans twoTimes

theorem period_annihilates_displacement_of_odd {M : Type*} [AddCommGroup M]
    (f : AddMonoid.End M) (cube : (f - 1) ^ 3 = 0)
    (m : ℕ) (period : f ^ m = 1) (odd : Odd m) (x : M) :
    m • (f x - x) = 0 := by
  have written : 1 + (f - 1) = f := by abel
  have annihilate := period_annihilates_cubic_difference_of_odd (f - 1) cube m
    (by rw [written, period]) odd
  have evaluated := congrArg (fun g : AddMonoid.End M => g x) annihilate
  change m • (f - 1) x = 0
  simpa [nsmul_eq_mul] using evaluated


theorem twice_annihilator_is_period {R : Type*} [Ring R]
    (d : R) (cube : d ^ 3 = 0) (n : ℕ) (annihilates : (n : R) * d = 0) :
    (1 + d) ^ (2 * n) = 1 := by
  obtain ⟨c, expansion, coefficient⟩ := cubic_expansion d cube (2 * n)
  have squareAnnihilates : (n : R) * d ^ 2 = 0 := by
    rw [pow_two, ← mul_assoc, annihilates, zero_mul]
  have linearTerm : ((2 * n : ℕ) : R) * d = 0 := by
    rw [Nat.cast_mul, mul_assoc, annihilates, mul_zero]
  have coefficientSum : c + n = 2 * n * n := by nlinarith
  have quadraticTerm : (c : R) * d ^ 2 = 0 := by
    calc
      _ = ((c : R) + n) * d ^ 2 := by rw [add_mul, squareAnnihilates, add_zero]
      _ = ((2 * n * n : ℕ) : R) * d ^ 2 := by rw [← Nat.cast_add, coefficientSum]
      _ = 0 := by rw [Nat.cast_mul, mul_assoc, squareAnnihilates, mul_zero]
  rw [expansion, linearTerm, quadraticTerm, add_zero, add_zero]

theorem cubic_difference_order_divides_twice_period {R : Type*} [Ring R]
    (d : R) (cube : d ^ 3 = 0) :
    addOrderOf d ∣ 2 * orderOf (1 + d) := by
  apply addOrderOf_dvd_of_nsmul_eq_zero
  rw [nsmul_eq_mul]
  exact twice_period_annihilates_cubic_difference d cube _ (pow_orderOf_eq_one (1 + d))

theorem cubic_period_divides_twice_difference_order {R : Type*} [Ring R]
    (d : R) (cube : d ^ 3 = 0) :
    orderOf (1 + d) ∣ 2 * addOrderOf d := by
  apply orderOf_dvd_of_pow_eq_one
  apply twice_annihilator_is_period d cube
  simpa only [nsmul_eq_mul] using addOrderOf_nsmul_eq_zero d

theorem cubic_period_eq_difference_order_of_odd {R : Type*} [Ring R]
    (d : R) (cube : d ^ 3 = 0) (odd : Odd (orderOf (1 + d))) :
    orderOf (1 + d) = addOrderOf d := by
  apply Nat.dvd_antisymm
  · exact (Nat.coprime_two_right.mpr odd).dvd_of_dvd_mul_left
      (cubic_period_divides_twice_difference_order d cube)
  · apply addOrderOf_dvd_of_nsmul_eq_zero
    rw [nsmul_eq_mul]
    exact period_annihilates_cubic_difference_of_odd d cube _ (pow_orderOf_eq_one (1 + d)) odd

end EngelLifting

#print axioms EngelLifting.square_period_annihilates_cubic_difference

#print axioms EngelLifting.period_square_annihilates_displacement

#print axioms EngelLifting.twice_period_annihilates_cubic_difference
#print axioms EngelLifting.period_annihilates_cubic_difference_of_odd

#print axioms EngelLifting.twice_period_annihilates_displacement
#print axioms EngelLifting.period_annihilates_displacement_of_odd

#print axioms EngelLifting.twice_annihilator_is_period
#print axioms EngelLifting.cubic_difference_order_divides_twice_period
#print axioms EngelLifting.cubic_period_divides_twice_difference_order
#print axioms EngelLifting.cubic_period_eq_difference_order_of_odd
