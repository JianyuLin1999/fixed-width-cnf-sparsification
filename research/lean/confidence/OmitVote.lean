import OmitVoteBill

/-!
# The four-voter inequality

Averaging over the four reference covers cancels the vertices
omitted unanimously. Each tied vertex contributes twice and a vertex
with three votes contributes once. A singleton vote offsets one unit.
Only edges between opposite pairs of voters can pay for the excess.
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open Dyad Dyad.Exact Dyad.Exact.Edit
open scoped Classical
noncomputable section
universe u v d
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {W A S : Finset V} {H : Graph V} {w : V → ℝ} {T : ℝ}
variable {f : I → Finset V} {J : Finset I} {i : I}

theorem four_vote_bill (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    (ho : ∀ i, Pure H W w T (f i)) (hi : i ∈ J) (b : Fin 4 → I) :
    2 * (mass w (voteSet (living W f J) f b 2) - mass w (living W f J \ f i)) ≤
      tieCharge H w (living W f J) f b 2 :=
  vote_bill hw hr hc ho hi Subset.rfl (by simp) b

theorem four_vote_mass (A : Finset V) (w : V → ℝ) (f : I → Finset V) (b : Fin 4 → I) :
    4 * mass w (voteSet A f b 2) - (∑ k, mass w (A \ f (b k))) =
      2 * mass w (voteLayer A f b 2) + mass w (voteLayer A f b 3) -
        mass w (voteLayer A f b 1) := by
  have hs : (∑ k, mass w (A \ f (b k))) = ∑ x ∈ A, ((ballot f b x).card:ℝ) * w x := by
    have he (k : Fin 4) : A \ f (b k) = A.filter fun x => x ∉ f (b k) := by
      ext x
      simp
    simp only [he,mass,sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [← sum_filter,sum_const,nsmul_eq_mul,ballot]
  rw [hs]
  simp only [mass,voteSet,voteLayer,sum_filter,Finset.mul_sum,← sum_add_distrib,
    ← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  have hn : (ballot f b x).card ≤ 4 := by simpa using card_le_univ (ballot f b x)
  interval_cases (ballot f b x).card <;> norm_num <;> ring

theorem four_vote_gap (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    (ho : ∀ i, Pure H W w T (f i)) (b : Fin 4 → I) (hb : ∀ k, b k ∈ J) :
    2 * mass w (voteLayer (living W f J) f b 2) +
      mass w (voteLayer (living W f J) f b 3) ≤
      mass w (voteLayer (living W f J) f b 1) +
        2 * tieCharge H w (living W f J) f b 2 := by
  have ht := sum_le_sum (s:=univ) fun k _ => four_vote_bill hw hr hc ho (hb k) b
  rw [← Finset.mul_sum,sum_sub_distrib,sum_const,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,nsmul_eq_mul] at ht
  norm_num at ht
  rw [four_vote_mass] at ht
  linarith only [ht]

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
