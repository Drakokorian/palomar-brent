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

section
open scoped BigOperators
open Finset PowerSeries
namespace ZNEW06
noncomputable section

abbrev K := ZMod 2
abbrev PS := PowerSeries K
local notation "X₂" => (PowerSeries.X : PS)
local notation "d₂" => (PowerSeries.derivative (R:=K))

/-- Literal positive-divisor sum. Nat.divisors 0 is empty; it is never
used as an input of the original positive-power coefficient definition. -/
def sigma (r k : ℕ) : ℕ := ∑ d ∈ k.divisors, d^r

def Sq (k : ℕ) : K := by
  classical
  exact if ∃ m : ℕ, m*m=k then 1 else 0

theorem k_add_self (x : K) : x+x=0 := by fin_cases x <;> decide
theorem k_sq (x : K) : x^2=x := by
  have h : ∀ a : ZMod 2, a^2=a := by decide
  exact h x
theorem k_nonzero_one {x : K} (h : x ≠ 0) : x=1 := by have hh : ∀ a : ZMod 2, a ≠ 0 → a=1 := by decide
                                                      exact hh x h
theorem ps_add_self (x : PS) : x+x=0 := by
  ext n
  rw [map_add,map_zero]
  exact k_add_self _
theorem ps_neg_self (x : PS) : -x=x := by
  have h := ps_add_self x
  linear_combination -h

theorem cast_nat_parity (d : ℕ) :
    (d:K)=if 2 ∣ d then 0 else 1 := by
  by_cases h : 2 ∣ d
  · rw [if_pos h]
    exact (ZMod.natCast_eq_zero_iff d 2).mpr h
  · rw [if_neg h]
    exact k_nonzero_one (fun hn=>h ((ZMod.natCast_eq_zero_iff d 2).mp hn))

/-- Divisor pairs related by swapping, with a possible unique diagonal. -/
theorem sigma_zero_mod (k : ℕ) (hk : k ≠ 0) : (sigma 0 k : K)=Sq k := by
  classical
  let D := k.divisorsAntidiagonal
  have hc : k.divisors.card=D.card := by
    unfold D
    rw [←Nat.map_div_right_divisors]
    simp
  have hs : (sigma 0 k:K)=∑ p ∈ D, (1:K) := by
    unfold sigma
    simp [hc]
  let off : ℕ×ℕ→K := fun p=>if p.1=p.2 then 0 else 1
  let diag : ℕ×ℕ→K := fun p=>if p.1=p.2 then 1 else 0
  have hcancel : ∑ p ∈ D, off p=0 := by
    refine Finset.sum_involution (fun p _=>p.swap) ?_ ?_ (fun p hp=>Nat.swap_mem_divisorsAntidiagonal.mpr hp) ?_
    · rintro ⟨a,b⟩ hp
      by_cases he : a=b
      · subst b; simp [off]
      · simp [off,he,Ne.symm he,k_add_self]
    · intro p hp hnz hswap
      have he : p.1=p.2 := (congrArg Prod.fst hswap).symm
      exact hnz (by simp [off,he])
    · intro p hp
      cases p
      rfl
  have hsplit : ∑ p ∈ D, (1:K)=∑ p ∈ D, (diag p+off p) := by
    apply sum_congr rfl
    intro p hp
    by_cases h : p.1=p.2 <;> simp [diag,off,h]
  rw [hs,hsplit,sum_add_distrib,hcancel,add_zero]
  unfold Sq
  split_ifs with h
  · obtain ⟨m,hm⟩ := h
    have hmD : (m,m)∈D := Nat.mem_divisorsAntidiagonal.mpr ⟨hm,hk⟩
    rw [sum_eq_single (m,m)]
    · simp [diag]
    · intro p hp hpne
      by_cases he : p.1=p.2
      · have hm2 := (Nat.mem_divisorsAntidiagonal.mp hp).1
        rw [←he,←hm] at hm2
        have h1 := Nat.mul_self_inj.mp hm2
        have h2 : p=(m,m) := Prod.ext h1 (he.symm.trans h1)
        exact (hpne h2).elim
      · simp [diag,he]
    · intro hnot
      exact (hnot hmD).elim
  · apply sum_eq_zero
    intro p hp
    have hp' := (Nat.mem_divisorsAntidiagonal.mp hp).1
    have hn : p.1 ≠ p.2 := fun he=>h ⟨p.1,by simpa [he] using hp'⟩
    simp [diag,hn]

/-- Every even divisor of a positive even integer is uniquely twice a divisor
of its half; for an odd integer the filtered set is empty. -/
theorem even_divisors {k : ℕ} (hk : k ≠ 0) :
    (k.divisors.filter (fun d=>2 ∣ d)).card =
       if 2 ∣ k then (k/2).divisors.card else 0 := by
  classical
  by_cases h : 2 ∣ k
  · rw [if_pos h]
    obtain ⟨t,ht⟩ := h
    have ht0 : t ≠ 0 := by omega
    let e : ℕ ↪ ℕ := ⟨fun d=>2*d,fun a b hab=>by change 2*a=2*b at hab; omega⟩
    have he : k.divisors.filter (fun d=>2 ∣ d) = (t.divisors.map e) := by
      ext d
      simp only [mem_filter,Nat.mem_divisors,mem_map,Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨⟨hdk,_⟩,⟨a,ha⟩⟩
        refine ⟨a,⟨?_,ht0⟩,ha.symm⟩
        rw [ha,ht] at hdk
        exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) hdk
      · rintro ⟨a,⟨hat,_⟩,ha⟩
        refine ⟨⟨?_,hk⟩,⟨a,ha.symm⟩⟩
        rw [←ha,ht]
        exact Nat.mul_dvd_mul_left 2 hat
    rw [he,card_map,ht,Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  · rw [if_neg h,Finset.card_eq_zero]
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro d hd
    exact h ((mem_filter.mp hd).2.trans (Nat.mem_divisors.mp (mem_filter.mp hd).1).1)

theorem sigma_one_mod (k : ℕ) (hk : k ≠ 0) :
    (sigma 1 k:K)=(sigma 0 k:K)+(if 2 ∣ k then (sigma 0 (k/2):K) else 0) := by
  classical
  have hcast : ∀ d : ℕ, (d:K)=1+(if 2 ∣ d then 1 else 0) := by
    intro d
    rw [cast_nat_parity]
    split_ifs <;> simp [k_add_self]
  unfold sigma
  simp only [pow_one,pow_zero,Nat.cast_sum,Nat.cast_one]
  rw [show (∑ d ∈ k.divisors,(d:K)) =
      ∑ d ∈ k.divisors,(1+(if 2 ∣ d then 1 else 0):K) by
        apply sum_congr rfl; intro d hd; exact hcast d]
  rw [sum_add_distrib]
  have hc : (∑ d ∈ k.divisors, (if 2 ∣ d then 1 else 0 : K)) =
      ((k.divisors.filter (fun d=>2 ∣ d)).card:K) := by
    rw [←sum_filter]
    simp
  rw [hc,even_divisors hk]
  split_ifs <;> simp

/-- Literal normalized integral series f_r / X, with unit constant term. -/
def UZ (r : ℕ) : PowerSeries ℤ := PowerSeries.mk (fun k=>(sigma r (k+1):ℤ))
def HZ (r : ℕ) : PowerSeries ℤ := PowerSeries.invOfUnit (UZ r) 1
def U (r : ℕ) : PS := PowerSeries.map (Int.castRingHom K) (UZ r)
def H (r : ℕ) : PS := PowerSeries.map (Int.castRingHom K) (HZ r)
def F : PS := X₂*U 0
def G : PS := X₂*U 1

theorem UZ_const (r : ℕ) : constantCoeff (UZ r)=1 := by
  rw [←coeff_zero_eq_constantCoeff_apply]
  simp [UZ,sigma,Nat.divisors_one]

theorem HZ_mul_UZ (r : ℕ) : HZ r*UZ r=1 :=
  PowerSeries.invOfUnit_mul _ _ (by simp [UZ_const])
theorem H_mul_U (r : ℕ) : H r*U r=1 := by
  unfold H U
  rw [←map_mul,HZ_mul_UZ,map_one]

theorem coeff_U (r k : ℕ) : coeff k (U r)=(sigma r (k+1):K) := by
  simp [U,UZ,PowerSeries.coeff_map]
theorem coeff_F_succ (k : ℕ) : coeff (k+1) F=Sq (k+1) := by
  rw [F,coeff_succ_X_mul,coeff_U]
  exact sigma_zero_mod _ (by omega)
theorem coeff_F_pos {k : ℕ} (hk : 0 < k) : coeff k F=Sq k := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  exact coeff_F_succ j
theorem coeff_F_zero : coeff 0 F=0 := by simp [F]
theorem coeff_G_zero : coeff 0 G=0 := by simp [G]
theorem coeff_G_pos {k : ℕ} (hk : 0 < k) : coeff k G=(sigma 1 k:K) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [G,coeff_succ_X_mul,coeff_U]

/-- Formal Frobenius coefficient law, proved via exact truncation and the
polynomial Frobenius expansion theorem. -/
theorem coeff_sq (f : PS) (n : ℕ) :
    coeff n (f^2)=if 2 ∣ n then coeff (n/2) f else 0 := by
  rw [pow_two,coeff_mul_eq_coeff_trunc_mul_trunc f f (Nat.lt_succ_self n)]
  rw [←pow_two,←Polynomial.coe_pow,Polynomial.coeff_coe,←Polynomial.map_frobenius_expand (R:=K) 2,Polynomial.coeff_map,
    Polynomial.coeff_expand (by decide : 0 < 2)]
  split_ifs with hn
  · rw [coeff_trunc,if_pos (by omega)]
    exact k_sq _
  · simp

theorem G_identity : G=F+F^2 := by
  ext n
  cases n with
  | zero => simp [G,F]
  | succ n =>
    have hp : 0 < n+1 := by omega
    rw [coeff_G_pos hp,map_add,coeff_F_pos hp,coeff_sq,sigma_one_mod _ (by omega)]
    rw [sigma_zero_mod _ (by omega)]
    by_cases h : 2 ∣ n+1
    · rw [if_pos h,if_pos h]
      have h2 : 0 < (n+1)/2 := by omega
      rw [coeff_F_pos h2,sigma_zero_mod _ (by omega)]
    · simp [h]

theorem coeff_fourth (f : PS) (k : ℕ) :
    coeff k (f^4)=if 4 ∣ k then coeff (k/4) f else 0 := by
  have he : f^4=(f^2)^2 := by rw [←pow_mul]
  rw [he,coeff_sq]
  split_ifs with h2 h4
  · rw [coeff_sq,if_pos (by omega : 2 ∣ k/2)]
    rw [Nat.div_div_eq_div_mul]
  · rw [coeff_sq,if_neg (by omega : ¬2 ∣ k/2)]
  · omega
  · rfl

theorem square_split {k : ℕ} (hk : 0 < k) :
    (if 4 ∣ k then Sq (k/4) else 0)=(if 2 ∣ k then Sq k else 0) := by
  classical
  by_cases hs : ∃ m : ℕ, m*m=k
  · obtain ⟨m,hm⟩ := hs
    have hsq : Sq k=1 := by simp [Sq,show ∃ a : ℕ,a*a=k from ⟨m,hm⟩]
    rw [hsq]
    by_cases h2 : 2 ∣ k
    · have hmd : 2 ∣ m := by
        rw [←hm] at h2
        rcases Nat.prime_two.dvd_mul.mp h2 with h|h <;> exact h
      obtain ⟨j,hj⟩ := hmd
      have he : k=4*(j*j) := by rw [←hm,hj]; ring
      have h4 : 4 ∣ k := ⟨j*j,he⟩
      have hq : k/4=j*j := by rw [he,Nat.mul_div_cancel_left _ (by decide : 0 < 4)]
      have hsq2 : Sq (k/4)=1 := by
        rw [hq]
        simp [Sq,show ∃ a : ℕ,a*a=j*j from ⟨j,rfl⟩]
      rw [if_pos h4,if_pos h2,hsq2]
    · have h4 : ¬4 ∣ k := by omega
      simp [h2,h4]
  · have hsq : Sq k=0 := by simp [Sq,hs]
    rw [hsq]
    by_cases h4 : 4 ∣ k
    · rw [if_pos h4]
      have hns : ¬∃ j : ℕ,j*j=k/4 := by
        rintro ⟨j,hj⟩
        have hprod : k=4*(k/4) := by omega
        apply hs
        refine ⟨2*j,?_⟩
        rw [hprod,←hj]
        ring
      simp [Sq,hns]
    · simp [h4]

theorem coeff_F_fourth_pos {k : ℕ} (hk : 0 < k) :
    coeff k (F^4) = if 2 ∣ k then Sq k else 0 := by
  rw [coeff_fourth]
  rw [←square_split hk]
  split_ifs with h
  · exact coeff_F_pos (by omega)
  · rfl

theorem F_derivative_identity : X₂*d₂ F=F+F^4 := by
  ext k
  cases k with
  | zero =>
    simp [F]
  | succ k =>
    rw [coeff_succ_X_mul,coeff_derivative,map_add,coeff_F_pos (by omega),
      coeff_F_fourth_pos (by omega)]
    have hcast : (k:K)+1 = (if 2 ∣ k+1 then 0 else 1) := by rw [←Nat.cast_succ,cast_nat_parity]
    rw [hcast]
    by_cases h : 2 ∣ k+1
    · simp only [h,if_true,mul_zero,k_add_self]
    · simp only [h,if_false,mul_one,add_zero]

theorem G_derivative_identity : X₂*d₂ G=G+G^2 := by
  have hd : d₂ G=d₂ F := by
    rw [G_identity,map_add,pow_two,Derivation.leibniz,smul_eq_mul]
    rw [ps_add_self,add_zero]
  have hs : (F+F^2)^2=F^2+F^4 := by
    calc
      _ = F^2+F^4+(F*F^2+F*F^2) := by ring
      _ = _ := by rw [ps_add_self,add_zero]
  rw [hd,F_derivative_identity,G_identity,hs]
  calc
    _ = _ := by
      have h := ps_add_self (F^2)
      linear_combination -h

/-- After removing the leading X, the two differential identities become
ordinary power-series differential equations; this avoids Laurent derivative
implementation assumptions. -/
theorem U_zero_derivative : d₂ (U 0)=X₂^2*(U 0)^4 := by
  have he := F_derivative_identity
  unfold F at he
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,derivative_X,mul_one] at he
  have h : X₂^2*d₂ (U 0)=X₂^4*(U 0)^4 := by
    linear_combination he
  apply (PowerSeries.X_pow_mul_inj (k:=2)).mp
  calc
    _ = _ := h
    _ = _ := by ring
theorem U_one_derivative : d₂ (U 1)=(U 1)^2 := by
  have he := G_derivative_identity
  unfold G at he
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,derivative_X,mul_one] at he
  have h : X₂^2*d₂ (U 1)=X₂^2*(U 1)^2 := by
    linear_combination he
  exact (PowerSeries.X_pow_mul_inj (k:=2)).mp h

theorem H_zero_derivative : d₂ (H 0)=X₂^2*(U 0)^2 := by
  have hu := H_mul_U 0
  have hd := (d₂).leibniz_of_mul_eq_one hu
  rw [smul_eq_mul,U_zero_derivative] at hd
  calc
    _ = _ := hd
    _ = -(X₂^2*(U 0)^2*((H 0*U 0)^2)) := by ring
    _ = _ := by rw [hu,one_pow,mul_one,ps_neg_self]
theorem H_one_derivative : d₂ (H 1)=1 := by
  have hu := H_mul_U 1
  have hd := (d₂).leibniz_of_mul_eq_one hu
  rw [smul_eq_mul,U_one_derivative] at hd
  calc
    _ = _ := hd
    _ = -((H 1*U 1)^2) := by ring
    _ = _ := by rw [hu,one_pow,ps_neg_self]

def A (r n : ℕ) : K := coeff n ((H r)^n)

theorem A_zero (r : ℕ) : A r 0=1 := by simp [A,coeff_one]
theorem A_even (r m : ℕ) : A r (2*m)=A r m := by
  unfold A
  have he : (H r)^(2*m)=((H r)^m)^2 := by rw [←pow_mul,mul_comm m 2]
  rw [he,coeff_sq,if_pos (dvd_mul_right 2 m)]
  rw [Nat.mul_div_cancel_left _ (by decide : 0 < 2)]

theorem odd_nsmul {n : ℕ} (hn : Odd n) (z : PS) : n • z=z := by
  obtain ⟨m,hm⟩ := odd_iff_exists_bit1.mp hn
  rw [hm,two_mul,add_nsmul,add_nsmul,ps_add_self,one_nsmul,zero_add]

theorem odd_pow_derivative (f : PS) {n : ℕ} (hn : Odd n) :
    d₂ (f^n)=f^(n-1)*d₂ f := by
  rw [Derivation.leibniz_pow,smul_eq_mul,odd_nsmul hn]

theorem A_one_zero : A 0 1=0 := by
  have he := congrArg (coeff 0) H_zero_derivative
  rw [coeff_derivative,coeff_X_pow_mul',if_neg (by decide : ¬2 ≤ 0)] at he
  simpa [A] using he

theorem A_zero_odd {n : ℕ} (hn : 3 ≤ n) (ho : Odd n) : A 0 n=A 0 (n-3) := by
  have hu : (H 0)^2*(U 0)^2=1 := by rw [←mul_pow,H_mul_U,one_pow]
  have hp : (H 0)^(n-1)*(U 0)^2=(H 0)^(n-3) := by
    rw [show n-1=n-3+2 by omega,pow_add,mul_assoc,hu,mul_one]
  have hd : d₂ ((H 0)^n)=X₂^2*(H 0)^(n-3) := by
    rw [odd_pow_derivative (H 0) ho,H_zero_derivative]
    calc
      _=X₂^2*((H 0)^(n-1)*(U 0)^2) := by ring
      _=_ := by rw [hp]
  have hc := congrArg (coeff (n-1)) hd
  rw [coeff_derivative,←Nat.cast_succ,show n-1+1=n by omega,
    show (n-1).succ=n by omega,ZMod.natCast_eq_one_iff_odd.mpr ho,mul_one,coeff_X_pow_mul',if_pos (by omega)] at hc
  change A 0 n=coeff (n-1-2) ((H 0)^(n-3)) at hc
  rw [show n-1-2=n-3 by omega] at hc
  exact hc

theorem A_one_odd {n : ℕ} (ho : Odd n) : A 1 n=A 1 (n-1) := by
  have hn : 0 < n := by
    obtain ⟨m,hm⟩:=odd_iff_exists_bit1.mp ho
    omega
  have hd : d₂ ((H 1)^n)=(H 1)^(n-1) := by
    rw [odd_pow_derivative (H 1) ho,H_one_derivative,mul_one]
  have hc := congrArg (coeff (n-1)) hd
  rw [coeff_derivative,←Nat.cast_succ,show n-1+1=n by omega,show (n-1).succ=n by omega,ZMod.natCast_eq_one_iff_odd.mpr ho,mul_one] at hc
  exact hc

theorem all_A_zero (n : ℕ) : A 0 n=1 ↔ 3 ∣ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n=0
    · subst n
      simp [A_zero]
    · by_cases he : 2 ∣ n
      · obtain ⟨m,hm⟩ := he
        have hm_lt : m < n := by omega
        have hdiv : 3 ∣ n ↔ 3 ∣ m := by omega
        conv_lhs => rw [hm,A_even]
        rw [ih m hm_lt,hdiv]
      · have ho : Odd n := by
          rw [Nat.odd_iff]
          omega
        by_cases h1 : n=1
        · subst n
          rw [A_one_zero]
          decide
        · have hge : 3 ≤ n := by
            have hh := Nat.odd_iff.mp ho
            omega
          have hlt : n-3 < n := by omega
          rw [A_zero_odd hge ho,ih (n-3) hlt]
          omega

theorem all_A_one (n : ℕ) : A 1 n=1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n=0
    · subst n
      exact A_zero 1
    · by_cases he : 2 ∣ n
      · obtain ⟨m,hm⟩ := he
        have hm_lt : m < n := by omega
        rw [hm,A_even]
        exact ih m hm_lt
      · have ho : Odd n := by
          rw [Nat.odd_iff]
          omega
        rw [A_one_odd ho]
        exact ih (n-1) (by omega)

/-! Literal integral Laurent-series statement. The reciprocal is the
unique inverse of the generating function in the Hahn/Laurent ring; it is
not an arbitrary power-series surrogate. -/
abbrev LS := HahnSeries ℤ ℤ

def brentF (r : ℕ) : LS :=
  HahnSeries.ofPowerSeries ℤ ℤ ((PowerSeries.X : PowerSeries ℤ)*UZ r)

def brentReciprocal (r : ℕ) : LS :=
  HahnSeries.single (-1:ℤ) (1:ℤ) * HahnSeries.ofPowerSeries ℤ ℤ (HZ r)

def brentConstant (r n : ℕ) : ℤ := ((brentReciprocal r)^n).coeff 0

theorem brentF_coeff_pos (r k : ℕ) :
    (brentF r).coeff ((k+1:ℕ):ℤ)=(sigma r (k+1):ℤ) := by
  unfold brentF
  rw [HahnSeries.ofPowerSeries_apply_coeff,coeff_succ_X_mul]
  simp [UZ]
theorem brentF_coeff_zero (r : ℕ) : (brentF r).coeff 0=0 := by
  unfold brentF
  have he := HahnSeries.ofPowerSeries_apply_coeff (Γ:=ℤ) ((PowerSeries.X : PowerSeries ℤ)*UZ r) 0
  simpa using he
theorem brentF_coeff_neg (r : ℕ) {j : ℤ} (hj : j < 0) :
    (brentF r).coeff j=0 := by
  unfold brentF
  rw [HahnSeries.ofPowerSeries_apply,HahnSeries.embDomain_notin_image_support]
  rintro ⟨k,hk,hkj⟩
  have hnon : 0 ≤ (k:ℤ) := by positivity
  change (k:ℤ)=j at hkj
  omega

theorem reciprocal_is_inverse (r : ℕ) : brentReciprocal r*brentF r=1 := by
  unfold brentReciprocal brentF
  rw [map_mul,HahnSeries.ofPowerSeries_X]
  calc
    _=(HahnSeries.single (-1:ℤ) (1:ℤ)*HahnSeries.single (1:ℤ) (1:ℤ))*
        (HahnSeries.ofPowerSeries ℤ ℤ (HZ r)*HahnSeries.ofPowerSeries ℤ ℤ (UZ r)) := by ring
    _=1 := by rw [HahnSeries.single_mul_single,←map_mul,HZ_mul_UZ,map_one]; simp [HahnSeries.single_zero_one]

theorem reciprocal_unique (r : ℕ) (g : LS) (hg : g*brentF r=1) :
    g=brentReciprocal r := by
  calc
    g=g*(brentReciprocal r*brentF r) := by rw [reciprocal_is_inverse,mul_one]
    _=brentReciprocal r*(g*brentF r) := by ring
    _=brentReciprocal r := by rw [hg,mul_one]

/-- The constant term of f_r^{-n} is exactly coefficient n of the integral
normalized reciprocal's nth power, not a bounded truncation. -/
theorem brentConstant_eq_coeff (r n : ℕ) :
    brentConstant r n=coeff n ((HZ r)^n) := by
  unfold brentConstant brentReciprocal
  rw [mul_pow,HahnSeries.single_pow,one_pow,←map_pow]
  have he : n • (-1:ℤ)=-(n:ℤ) := by simp [nsmul_eq_mul]
  rw [he]
  have hc := HahnSeries.coeff_single_mul_add (r:=(1:ℤ))
      (x:=HahnSeries.ofPowerSeries ℤ ℤ ((HZ r)^n)) (a:=(n:ℤ)) (b:=-(n:ℤ))
  simpa only [add_neg_cancel,one_mul,HahnSeries.ofPowerSeries_apply_coeff] using hc

/-- Coefficientwise reduction of the genuine integer Laurent inverse. -/
theorem brentConstant_mod (r n : ℕ) : (brentConstant r n:K)=A r n := by
  rw [brentConstant_eq_coeff]
  unfold A H
  rw [←map_pow,coeff_map]
  rfl

theorem cast_int_odd (z : ℤ) : (z:K)=1 ↔ Odd z := by
  rw [←Int.cast_one,ZMod.intCast_eq_intCast_iff',odd_iff_exists_bit1]
  constructor
  · intro h
    exact ⟨z/2,by omega⟩
  · rintro ⟨m,hm⟩
    omega

/-- Entire original positive-integer Conjecture 8, both clauses. -/
theorem Brent_Conjecture8 :
    (∀ n : ℕ, 0 < n → (Odd (brentConstant 0 n) ↔ 3 ∣ n)) ∧
    (∀ n : ℕ, 0 < n → Odd (brentConstant 1 n)) := by
  constructor
  · intro n hn
    rw [←cast_int_odd,brentConstant_mod]
    exact all_A_zero n
  · intro n hn
    rw [←cast_int_odd,brentConstant_mod]
    exact all_A_one n

#print axioms Brent_Conjecture8
#print axioms brentConstant_eq_coeff
#print axioms reciprocal_unique
#print axioms sigma_zero_mod
#print axioms sigma_one_mod
#print axioms coeff_sq
#print axioms all_A_zero
#print axioms all_A_one

end
end ZNEW06
end

#print axioms ZNEW06.Brent_Conjecture8
#print axioms ZNEW06.reciprocal_unique
