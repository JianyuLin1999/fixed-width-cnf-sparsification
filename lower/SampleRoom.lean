import SampleBridge
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Bounds

/-! A direct integer parameter check. For h=u^16, M=u^44, q=u^43,
an s-set level with 8 ≤ s ≤ h/2 admits simultaneous empirical rarity
whenever the population risk is at most 1/u^8. -/
namespace Phase9.SampleRoom
open Finset Phase9.SampleBridge
open scoped Classical
theorem choose_cheap (u q : ℕ) : (u*q).choose q ≤ (3*u)^q := by
  have upper := Nat.choose_le_pow_div (α:=ℝ) q (u*q)
  have exp : ((q:ℝ)^q)/(q.factorial:ℝ) ≤ (3:ℝ)^q := by
    apply (Real.pow_div_factorial_le_exp (q:ℝ) (by positivity : (0:ℝ)≤q) q).trans
    have eq : Real.exp (q:ℝ)=(Real.exp 1)^q := by simp
    rw [eq]; exact pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le _
  have cast : (((u*q).choose q):ℝ) ≤ ((3:ℝ)*u)^q := by
    apply upper.trans
    push_cast
    rw [mul_pow,mul_pow]
    calc
      _ = (u:ℝ)^q*((q:ℝ)^q/(q.factorial:ℝ)) := by ring
      _ ≤ (u:ℝ)^q*3^q := mul_le_mul_of_nonneg_left exp (by positivity)
      _ = _ := mul_comm ..
  exact_mod_cast cast

theorem cheap_room {N u q D K M : ℕ} (h3 : 3≤u) (pos : 0<q) (Mvalue : M=u*q)
    (des : K≤u^q) (thin : 4*u^3*D≤N) (col : 4*M^2≤N) :
    K*(M.choose q*D^q*N^(M-q))+N*(M.choose 2*N^(M-2)) < N^M := by
  have qm : q≤M := by rw [Mvalue]; nlinarith
  have two : 2≤M := by rw [Mvalue]; nlinarith
  have np : 0<N := by nlinarith
  have four : 4≤4^q := by simpa using Nat.pow_le_pow_right (by decide : 0<4) (show 1≤q by omega)
  have ch : M.choose q≤(u^2)^q := by
    rw [Mvalue]
    exact (choose_cheap u q).trans (Nat.pow_le_pow_left (by nlinarith : 3*u≤u^2) _)
  have first : 4*(K*(M.choose q*D^q*N^(M-q))) ≤ N^M := by
    calc
      _ ≤ 4^q*(u^q*((u^2)^q*D^q*N^(M-q))) := by gcongr
      _ = (4*u^3*D)^q*N^(M-q) := by simp only [mul_pow]; ring
      _ ≤ N^q*N^(M-q) := by gcongr
      _ = _ := by rw [←pow_add]; congr 1; omega
  have second : 4*(N*(M.choose 2*N^(M-2)))≤N^M := by
    have cheap := (Nat.mul_le_mul_left 4 (Nat.choose_le_pow M 2)).trans col
    calc
      _ = (4*M.choose 2)*(N*N^(M-2)) := by ring
      _ ≤ N*(N*N^(M-2)) := by gcongr
      _ = N^2*N^(M-2) := by ring
      _ = _ := by rw [←pow_add]; congr 1; omega
  have yes : 0<N^M := pow_pos np M
  omega

variable {V : Type*} [Fintype V] [DecidableEq V]
theorem small_count (k : ℕ) (hh : 0<Fintype.card V) :
    (small (V:=V) k).card≤(k+1)*(Fintype.card V)^k := by
  apply (small_card k).trans
  calc
    _ ≤ ∑ _j∈range (k+1),(Fintype.card V)^k := by
      apply sum_le_sum
      intro j hj; exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_right hh (by have := mem_range.mp hj; omega))
    _ = _ := by simp

theorem description_price (u : ℕ) (hu : 16≤u) (size : Fintype.card V=u^16) :
    Fintype.card (Code V) ≤ u^(u^43) := by
  have up : 0<u := by omega
  have hp : 0<Fintype.card V := by rw [size]; positivity
  have h2 := small_count (V:=V) 2 hp
  have h3 := small_count (V:=V) 3 hp
  rw [size] at h2 h3
  have base : (small (V:=V) 3).card+1 ≤ u^64 := by
    have aux : 5≤u^16 := (by decide : 5≤16^16).trans (Nat.pow_le_pow_left hu _)
    have positive : 1≤u^48 := pow_pos up _
    have pp : (u^16)^3 = u^48 := by rw [←pow_mul]
    rw [pp] at h3
    calc
      _ ≤ 5*u^48 := by omega
      _ ≤ u^16*u^48 := by gcongr
      _ = _ := by rw [←pow_add]
  have ex : 64*(small (V:=V) 2).card ≤ u^43 := by
    have aux : 192≤u^11 := (by decide : 192≤16^11).trans (Nat.pow_le_pow_left hu _)
    have pp : (u^16)^2=u^32 := by rw [←pow_mul]
    rw [pp] at h2
    calc
      _ ≤ 192*u^32 := by omega
      _ ≤ u^11*u^32 := by gcongr
      _ = _ := by rw [←pow_add]
  calc
    _ = _ := code_count (V:=V)
    _ ≤ (u^64)^(small (V:=V) 2).card := Nat.pow_le_pow_left base _
    _ = u^(64*(small (V:=V) 2).card) := by rw [pow_mul]
    _ ≤ _ := Nat.pow_le_pow_right up ex

theorem level_price {u s : ℕ} (hu : 16≤u) (hs : 8≤s) (half : s≤u^16/2) :
    4*(u^44)^2 ≤ (u^16).choose s := by
  let h := u^16
  have mono (a b : ℕ) (ab : a≤b) (bh : b≤h/2) : h.choose a≤h.choose b := by
    induction ab with
    | refl => rfl
    | step ab ih => exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))
  have ub : 4*(8).factorial ≤ u^8 := (by decide : 4*(8).factorial≤16^8).trans (Nat.pow_le_pow_left hu _)
  have lower : u^12 ≤ h+1-8 := by
    have aux : 16≤u^4 := (by decide : 16≤16^4).trans (Nat.pow_le_pow_left hu _)
    have up : 1≤u^12 := Nat.pow_pos (show 0<u by omega)
    have hp : h=u^12*u^4 := by dsimp [h]; rw [←pow_add]
    have hh := Nat.mul_le_mul_left (u^12) aux
    rw [hp]; omega
  have main : (h+1-8)^8 ≤ h.choose 8*(8).factorial := by
    have h0 := Nat.pow_le_choose (α:=ℚ) 8 h
    have h1 := (div_le_iff₀ (by positivity : (0:ℚ)<(8).factorial)).mp h0
    exact_mod_cast h1
  have res : (4*(u^44)^2)*(8).factorial ≤ h.choose 8*(8).factorial := by
    calc
      _ = (4*(8).factorial)*u^88 := by rw [←pow_mul]; ring
      _ ≤ u^8*u^88 := by gcongr
      _ = (u^12)^8 := by rw [←pow_add,←pow_mul]
      _ ≤ (h+1-8)^8 := Nat.pow_le_pow_left lower _
      _ ≤ _ := main
  exact (Nat.le_of_mul_le_mul_right res (Nat.factorial_pos _)).trans (mono 8 s hs half)

theorem parameters (u s : ℕ) (hu : 16≤u) (size : Fintype.card V=u^16) (hs : 8≤s)
    (half : s≤u^16/2) :
    let N := (Fintype.card V).choose s
    let m0 := N/u^8
    let M := u^44
    let q := u^43
    Fintype.card (Code V)*(M.choose q*m0^q*N^(M-q)) + N*(M.choose 2*N^(M-2)) < N^M := by
  dsimp only
  have up : 0<u := by omega
  have powdiff : 4*u^3≤u^8 := by
    have aux : 4≤u^5 := (by decide : 4≤16^5).trans (Nat.pow_le_pow_left hu _)
    calc
      _ ≤ u^5*u^3 := by gcongr
      _ = _ := by rw [←pow_add]
  apply cheap_room (u:=u) (by omega) (pow_pos up _) (by rw [show 44=43+1 by decide,pow_succ,mul_comm])
    (description_price u hu size)
  · exact (Nat.mul_le_mul_right _ powdiff).trans (by rw [mul_comm]; exact Nat.div_mul_le_self ..)
  · rw [size]; exact level_price hu hs half
end Phase9.SampleRoom
