import HeavyPairUpper
import HeavySharp

/-!
# The exact unit-budget extremum with two unrestricted sites per edge
-/
namespace Flagship.Containers.Routing.Precision.Heavy
open Finset Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H : Graph V} {W S E Y : Finset V}
variable {w : V → ℝ} {t T q a : ℝ} {r k : ℕ}
variable {A B C D : Finset V} {G : Graph V} {s M x : ℝ}

def pairAttainable (r : ℕ) (t : ℝ) : Set ℝ :=
  {z | ∃ (W : Finset ℕ) (H : Graph ℕ) (w : ℕ → ℝ), ranked H W r ∧
    (∀ v, 0 < w v) ∧ (∀ E ∈ H, (E.filter (fun v => w v < 1)).card ≤ 2) ∧
    Costly H w 1 ∧ z = survive H W w t}

theorem pair_unit (hr : 1 ≤ r) (ht : 0 ≤ t) (hH : ranked H W r)
    (hw : ∀ v, 0 < w v) (hl : ∀ E ∈ H, (E.filter (fun v => w v < 1)).card ≤ 2)
    (hc : Costly H w 1) :
    survive H W w t ≤ miss t r := by
  by_cases h : r = 1
  · have hl' : ∀ E ∈ H, (E.filter (fun v => w v < 1)).card ≤ 1 :=
      fun E he => (card_filter_le _ _).trans ((hH E he).2.2.trans h.le)
    simpa only [rpow_one,miss] using mixed hr ht hH hw hl' hc
  obtain ⟨k,hk⟩ : ∃ k, r = k+2 := ⟨r-2,by omega⟩
  subst r
  simpa only [rpow_one,miss] using two_light_power ht zero_le_one le_rfl hH hw hl hc

theorem pair_exact (hr : 1 ≤ r) (ht : 0 ≤ t) :
    IsGreatest (pairAttainable r t) (miss t r) := by
  constructor
  · obtain ⟨W,H,hH,_,hc,h⟩ := attain hr 1
    rw [Nat.cast_one] at hc
    exact ⟨W,H,fun _ => 1,hH,fun _ => zero_lt_one,by simp,hc,by simpa using (h t).symm⟩
  rintro z ⟨W,H,w,hH,hw,hl,hc,rfl⟩
  exact pair_unit hr ht hH hw hl hc

theorem pair_independent (hr : 1 ≤ r) (ht : 0 ≤ t) (hH : ranked H W r)
    (hw : ∀ v, 0 < w v) (hl : ∀ E ∈ H, (E.filter (fun v => w v < 1)).card ≤ 2)
    (hc : ∀ G, Covers G H → 1 ≤ ∑ E ∈ G, ∏ v ∈ E, w v) :
    independent_probability W H (fun i => 1-exp (-(t*w i))) ≤ 1-(1-exp (-t))^r := by
  rw [←law_formula]
  exact pair_unit hr ht hH hw hl (lower hw hc)

end
end Flagship.Containers.Routing.Precision.Heavy
