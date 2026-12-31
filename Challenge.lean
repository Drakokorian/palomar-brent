module

public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.NumberTheory.Divisors
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Field.ZMod

@[expose] public section

open scoped BigOperators
open Finset PowerSeries
namespace ZNEW06
noncomputable section
/-- Divisor power sum. -/
def sigma (r k : ℕ) : ℕ := ∑ d ∈ k.divisors, d^r

/-- Normalized generating function. -/
def UZ (r : ℕ) : PowerSeries ℤ := PowerSeries.mk (fun k=>(sigma r (k+1):ℤ))

/-- Unit inverse. -/
def HZ (r : ℕ) : PowerSeries ℤ := PowerSeries.invOfUnit (UZ r) 1

/-- Integral series with integer exponents. -/
abbrev LS := HahnSeries ℤ ℤ

/-- Generating function with zero constant term. -/
def brentF (r : ℕ) : LS :=
  HahnSeries.ofPowerSeries ℤ ℤ ((PowerSeries.X : PowerSeries ℤ)*UZ r)

/-- Laurent reciprocal. -/
def brentReciprocal (r : ℕ) : LS :=
  HahnSeries.single (-1:ℤ) (1:ℤ) * HahnSeries.ofPowerSeries ℤ ℤ (HZ r)

/-- Constant coefficient of its nth power. -/
def brentConstant (r n : ℕ) : ℤ := ((brentReciprocal r)^n).coeff 0

/-- Brent’s Conjecture 8 for positive indices. -/
theorem Brent_Conjecture8 :
    (∀ n : ℕ, 0 < n → (Odd (brentConstant 0 n) ↔ 3 ∣ n)) ∧
    (∀ n : ℕ, 0 < n → Odd (brentConstant 1 n)) := by
  sorry

/-- Uniqueness of the reciprocal. -/
theorem reciprocal_unique (r : ℕ) (g : LS) (hg : g*brentF r=1) :
    g=brentReciprocal r := by
  sorry

/-- Existence of the inverse. -/
theorem reciprocal_is_inverse (r : ℕ) : brentReciprocal r*brentF r=1 := by
  sorry

end
end ZNEW06
