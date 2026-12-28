import QuadPools

/-!
# The row bounds persist on larger families
-/

namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {H : Graph V} {W : Finset V} {w : V → ℝ} {T : ℝ}
variable {f : I → Finset V} {J P Q R S : Finset I} {p k l : I}
variable {K D E : Finset (Finset I)} {i j r : I} {v₀ : V}
variable {n : ℕ} {u₀ : V}

theorem focus_thirty_three (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    (hi : Injective f) (ho : ∀ i, Pure H W w T (f i))
    (hn : J.card = 33) (hz : left W w f T J < 6) : Failure W w f T J 5 := by
  obtain ⟨m,hm,S,hs,a,_⟩ := (of_optima hw hr hc hi ho).focus (J:=J) (m:=5)
    (by push_cast; linarith only [hz]) (by rw [hn];decide)
  have hk := a.thirty_three hw hr hc ho
  obtain rfl : S = J := eq_of_subset_of_card_le hs (by omega)
  have hh := seventeen_residual hw hr hc hi ho (J:=S) (by omega)
  have hm' : (4:ℝ) < m := by linarith only [a.cap,hh]
  have hm'' : 4 < m := by exact_mod_cast hm'
  obtain rfl : m = 5 := by omega
  exact a

theorem row_bounds (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    (hi : Injective f) (ho : ∀ i, Pure H W w T (f i))
    (hn : 32 < J.card) (hz : left W w f T J < 6)
    (hq : RowAt f J Q) :
    Q.card ≤ 15 ∧ 3/2 ≤ extra W w f J Q ∧ left W w f T Q < 9/2 := by
  have h := of_optima hw hr hc hi ho
  have hu : Q.card ≤ 16 := by
    by_contra! ht
    have hh := seventeen_residual hw hr hc hi ho ht
    linarith only [hz,hh,h.price_drop hq]
  obtain ⟨S,h₁,h₂,h₃⟩ := exists_subsuperset_card_eq hq.sub.1 (show Q.card ≤ 33 by omega) hn
  have he : left W w f T S ≤ left W w f T J :=
    sub_le_sub_left (h.mono (core_anti h₂)) _
  have hs := he.trans_lt hz
  have a := focus_thirty_three hw hr hc hi ho h₃ hs
  have hr' : RowAt f S Q := by
    obtain ⟨v,hv⟩ := hq.witness
    exact ⟨⟨h₁,fun t => by have := card_le_card t;omega⟩,hq.ne,v,
      by rw [omissions_inside h₂,hv,inter_eq_right.mpr h₁]⟩
  have hx := a.pool_lower hw hr hc ho h₃ hs hr'
  have hx' : 3/2 ≤ extra W w f J Q := by
    exact hx.trans (h.mono (sdiff_subset_sdiff Subset.rfl (core_anti h₂)))
  exact ⟨a.fifteen_bound hw hr hc ho h₃ hs hr',hx',
    by linarith only [hz,left_drop (T:=T) hq hx']⟩

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
