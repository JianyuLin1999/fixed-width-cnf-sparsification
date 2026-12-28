import TraceUnpaid

/-!
# Separating every pair by a restricted pattern of omissions
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {A W U X Y S F E D B Z : Finset V} {v₀ u₀ : V}
variable {w : V → ℝ} {a b c t s p q x y z δ L T ε R η M : ℝ}
variable {k m n h r : ℕ}
variable {d C : ℝ}
variable {f : I → Finset V} {P Q J R₀ : Finset I} {i j : I}
variable {A₀ B₀ S₀ : Finset I} {k₀ : I} {M₀ : ℝ}

variable {H G : Graph V}
open Dyad Dyad.Exact Dyad.Exact.Edit

def avoidsEdges (H : Graph V) (A : Finset V) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, ({x,y} : Finset V) ∉ H

/-- All independent omission patterns, including the empty pattern. -/
def restrictionWords (H : Graph V) (S : Finset V) :=
  S.powerset.filter (avoidsEdges H)

theorem trace_word (ho : ∀ i, Pure H W w T (f i)) (i : I) (S : Finset V) :
    S \ f i ∈ restrictionWords H S := by
  rw [restrictionWords,mem_filter,avoidsEdges]
  refine ⟨mem_powerset.mpr sdiff_subset,fun x hx y hy he => ?_⟩
  obtain ⟨v,hv,hv'⟩ := touches.mp (ho i).2.2 _ he
  rcases mem_insert.mp hv with rfl|hv
  · exact (mem_sdiff.mp hx).2 hv'
  exact (mem_sdiff.mp hy).2 ((mem_singleton.mp hv) ▸ hv')

theorem trace_word_bound
    (ho : ∀ i, Pure H W w T (f i))
    (h : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → S \ f i ≠ S \ f j) :
    J.card ≤ (restrictionWords H S).card :=
  card_le_card_of_injOn (fun i => S \ f i)
    (fun i _ => trace_word ho i S)
    (fun i hi j hj he => by_contra fun hn => h i hi j hj hn he)

theorem Failure.path_words (a : Failure W w f T J m)
    (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    (ho : ∀ i, Pure H W w T (f i)) (hd : LightPathFree H (W \ S) w) :
    J.card ≤ (restrictionWords H S).card := by
  refine trace_word_bound ho fun i hi j hj hn he => a.all_exchanges hw hr hc ho hi hj hn ?_
  have hs : (f i \ f j) ∪ (f j \ f i) ⊆ W \ S := by
    intro v hv
    rcases mem_union.mp hv with hv|hv
    · obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hv
      refine mem_sdiff.mpr ⟨(ho i).1 h₁,fun h => ?_⟩
      have ht : v ∈ S \ f j := mem_sdiff.mpr ⟨h,h₂⟩
      rw [←he] at ht
      exact (mem_sdiff.mp ht).2 h₁
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hv
    refine mem_sdiff.mpr ⟨(ho j).1 h₁,fun h => ?_⟩
    have ht : v ∈ S \ f i := mem_sdiff.mpr ⟨h,h₂⟩
    rw [he] at ht
    exact (mem_sdiff.mp ht).2 h₁
  exact fun a ha b hb c hc d hd' e he' =>
    hd a (hs ha) b (hs hb) c (hs hc) d (hs hd') e (hs he')

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
