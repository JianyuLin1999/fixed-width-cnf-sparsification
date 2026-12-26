import SplitQuarterBase

/-!
# Overlap forced by two unit charges

Write `c` for the cost of a row. Two labels outside it both charge a
unit to the same pool, so at least `2-c` is omitted by both labels.
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {W U S D B : Finset V}
variable {w : V → ℝ} {t s x T : ℝ}
variable {m n : ℕ}
variable {f : I → Finset V} {P Q J : Finset I} {i j k l o : I}

theorem Family.pair_price (h : Family W w f T) (hi : i ∈ J) (hj : j ∈ J) :
    extra W w f J {i,j} + mass w (f i \ f j) ≤ left W w f T J := by
  have he := h.directed_left (show i ∈ ({i,j} : Finset I) by simp)
    (show j ∈ ({i,j} : Finset I) by simp)
  have hz := extra_add (W:=W) (w:=w) (f:=f) (insert_subset hi (singleton_subset_iff.mpr hj))
  unfold left at *
  linarith only [he,hz]

theorem Family.shared_charge (h : Family W w f T) (hp : RowAt f J P)
    (hi : i ∈ P) (hj : j ∈ J) (hk : k ∈ J) (ha : j ∉ P) (hb : k ∉ P) :
    2 - extra W w f J P ≤ mass w ((f i \ f j) \ f k) := by
  let X := pool W f J P
  have hd : 1 ≤ mass w (X \ f j) := by
    dsimp [X]
    rw [pool_charge hj]
    exact h.charge hp hj ha
  have he : 1 ≤ mass w (X \ f k) := by
    dsimp [X]
    rw [pool_charge hk]
    exact h.charge hp hk hb
  have ht : mass w ((X \ f j) ∩ (X \ f k)) ≤ mass w ((f i \ f j) \ f k) := by
    apply h.mono
    intro v hv
    obtain ⟨h₁,h₂⟩ := mem_inter.mp hv
    obtain ⟨hx,hj'⟩ := mem_sdiff.mp h₁
    exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨core_in hi (mem_sdiff.mp hx).1,hj'⟩,
      (mem_sdiff.mp h₂).2⟩
  have hx : mass w ((X \ f j) ∪ (X \ f k)) ≤ extra W w f J P :=
    h.mono (show (X \ f j) ∪ (X \ f k) ⊆ X from union_subset sdiff_subset sdiff_subset)
  have hf : mass w ((X \ f j) ∪ (X \ f k)) + mass w ((X \ f j) ∩ (X \ f k)) =
      mass w (X \ f j) + mass w (X \ f k) := sum_union_inter
  linarith only [hd,he,ht,hx,hf]

theorem Family.opposite_pair (h : Family W w f T) (hu : left W w f T J < 3)
    (hp : RowAt f J {i,l}) (hil : i ≠ l) (hj : j ∈ J) (hk : k ∈ J) (hjk : j ≠ k)
    (ha : j ∉ ({i,l} : Finset I)) (hb : k ∉ ({i,l} : Finset I)) :
    RowAt f J {j,k} := by
  have hi : i ∈ J := hp.sub.1 (by simp)
  have hl : l ∈ J := hp.sub.1 (by simp)
  have ht := h.shared_charge hp (by simp : i ∈ ({i,l} : Finset I)) hj hk ha hb
  have hn : ((f i \ f j) \ f k).Nonempty := by
    by_contra! he
    rw [he,mass,sum_empty] at ht
    linarith only [hu,h.directed hil,h.pair_price hi hl,ht]
  obtain ⟨v,hv⟩ := hn
  obtain ⟨hv,hvk⟩ := mem_sdiff.mp hv
  obtain ⟨hvi,hvj⟩ := mem_sdiff.mp hv
  exact h.pair_presence hu hi hj hk hjk hvi hvj hvk

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
