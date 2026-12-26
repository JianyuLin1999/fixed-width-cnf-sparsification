import SplitQuarterPairs

/-!
# Shared weight of two omissions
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

theorem Family.pair_common (h : Family W w f T) (g : OnGrid w 4)
    (hs : Separated w f J) (hu : left W w f T J < 3)
    (hp : RowAt f J {l,o}) (hlo : l ≠ o)
    (hi : i ∈ J) (hj : j ∈ J) (hk : k ∈ J)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (ha : j ∉ ({l,o} : Finset I)) (hb : k ∉ ({l,o} : Finset I)) :
    13/4 - left W w f T J ≤ mass w ((f i \ f j) \ f k) := by
  let X := pool W f J {l,o}
  have hc : mass w X + 5/4 ≤ left W w f T J :=
    h.pair_cap g hs (hp.sub.1 (by simp)) (hp.sub.1 (by simp)) hlo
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
    have hk' := (mem_sdiff.mp h₂).2
    have hl : v ∈ f l := core_in (by simp : l ∈ ({l,o} : Finset I)) (mem_sdiff.mp hx).1
    exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨h.pair_hit hu (hp.sub.1 (by simp)) hj hk hjk
      hl hj' hk' hi hij hik,hj'⟩,hk'⟩
  have hu' := h.mono (show (X \ f j) ∪ (X \ f k) ⊆ X from
    union_subset sdiff_subset sdiff_subset)
  have hf : mass w ((X \ f j) ∪ (X \ f k)) + mass w ((X \ f j) ∩ (X \ f k)) =
      mass w (X \ f j) + mass w (X \ f k) := sum_union_inter
  linarith

theorem Family.pair_across (h : Family W w f T) (g : OnGrid w 4)
    (hs : Separated w f J) (hu : left W w f T J < 3)
    (hp : RowAt f J {l,o}) (hlo : l ≠ o)
    (hj : j ∈ J) (hk : k ∈ J) (hjk : j ≠ k)
    (ha : j ∉ ({l,o} : Finset I)) (hb : k ∉ ({l,o} : Finset I)) :
    RowAt f J {j,k} := by
  have hl : l ∈ J := hp.sub.1 (by simp)
  have he := h.pair_common g hs hu hp hlo hl hj hk
    (fun he => ha (by rw [← he];simp)) (fun he => hb (by rw [← he];simp)) hjk ha hb
  have hn : ((f l \ f j) \ f k).Nonempty := by
    by_contra! he'
    rw [he',mass,sum_empty] at he
    linarith
  obtain ⟨v,hv⟩ := hn
  obtain ⟨hv,hk'⟩ := mem_sdiff.mp hv
  obtain ⟨hv,hj'⟩ := mem_sdiff.mp hv
  exact h.pair_presence hu hl hj hk hjk hv hj' hk'

theorem Family.pair_disjoint (h : Family W w f T) (hu : left W w f T J < 3)
    (hi : i ∈ J) (hj : j ∈ J) (hk : k ∈ J) (hl : l ∈ J)
    (hjk : j ≠ k) (hlj : l ≠ j) (hlk : l ≠ k) :
    Disjoint ((f i \ f j) \ f k) ((f i \ f j) \ f l) := by
  refine disjoint_left.mpr fun v hv he => ?_
  obtain ⟨hv,hk'⟩ := mem_sdiff.mp hv
  obtain ⟨hv,hj'⟩ := mem_sdiff.mp hv
  exact (mem_sdiff.mp he).2 (h.pair_hit hu hi hj hk hjk hv hj' hk' hl hlj hlk)

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
