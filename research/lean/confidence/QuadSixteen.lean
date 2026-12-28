import QuadCost
import QuadExterior
import QuadRigidity

/-!
# Excluding a sixteen-label row from a focused family of thirty-three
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

theorem Failure.exclude_sixteen (a : Failure W w f T J 5)
    (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    (ho : ∀ i, Pure H W w T (f i)) (hn : J.card = 33) (hz : left W w f T J < 6)
    (hq : RowAt f J Q) (he : Q.card = 16) : False := by
  have hx := a.sixteen_cost hw hr hc ho hn hz hq he
  have h₀ : left W w f T Q < 9/2 := by linarith only [hz,left_drop (T:=T) hq hx]
  obtain ⟨K,d,hK,_⟩ := a.fam.four_cube hw hr hc ho (a.separated.sub hq.sub.1) he h₀
  have c : CubeTest W w f T J Q K 4 := by
    refine ⟨d,a.fam,hq,?_,?_,?_,a.sixteen_short hn hq.sub.1 he.le⟩
    · push_cast
      linarith only [h₀]
    · push_cast
      linarith only [hz]
    intro A hA
    have h₃ := a.fam.six_separated ho
      (a.separated.sub ((d.halves A hA).trans hq.sub.1)) (by rw [hK A hA];decide)
    push_cast
    linarith only [h₃]
  obtain ⟨P,hp,hd,hb⟩ := a.nine_opposite hw hr hc ho hn hz hq (by omega)
  obtain ⟨k,hk⟩ := a.other_label hn hq hp
  obtain ⟨p,hm,hu⟩ := c.missing (l:=k) (mem_sdiff.mpr ⟨(mem_sdiff.mp hk).1,
    fun h => (mem_sdiff.mp hk).2 (mem_union_left _ h)⟩)
  obtain ⟨R,hR,hpr,ht⟩ := a.nine_through hn hq (by omega) hp hd
    (a.nine_pool hw hr hc ho hz hp hb) hk hm
  exact hu R hR hpr ht

theorem Failure.fifteen_bound (a : Failure W w f T J 5)
    (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    (ho : ∀ i, Pure H W w T (f i)) (hn : J.card = 33) (hz : left W w f T J < 6)
    (hq : RowAt f J Q) : Q.card ≤ 15 := by
  have h : 2 * Q.card < J.card := by exact_mod_cast a.row_half hq
  have h' : Q.card ≠ 16 := a.exclude_sixteen hw hr hc ho hn hz hq
  omega

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
