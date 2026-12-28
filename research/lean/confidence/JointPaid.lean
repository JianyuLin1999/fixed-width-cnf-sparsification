import JointSlots

/-!
# When trace classes pay for separating coordinates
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

def rowPaid (H : Graph V) (w : V → ℝ) (U E R F : Finset V) (v : V) : Prop :=
  ∃ B ∈ slots w E (adj H U) R, v ∈ B ∧ B ⊆ F

def paidTrace (H : Graph V) (W : Finset V) (w : V → ℝ)
    (f : I → Finset V) (J : Finset I) (i : I) (P : Finset I) (j : I) : Prop :=
  ∀ v ∈ living W f J \ f i, v ∈ f j →
    rowPaid H w (living W f J \ f i) (living W f J ∩ f i)
      (living W f P ∩ f j) (f j) v

/-- A paid row on the positive side is also paid on the negative side.
On the latter, its entire class is unavailable for variation. -/
theorem joint_transfer (hw : ∀ v, 0 < w v)
    (ho : ∀ i, Pure H W w T (f i)) (hq : Q ∈ traceParts W f J i)
    (hk : k₀ ∈ Q) (hv : v₀ ∈ living W f J \ f i) (hn : v₀ ∉ f k₀)
    (hb : B ∈ slots w (living W f J ∩ f i) (adj H (living W f J \ f i)) A)
    (hv' : v₀ ∈ B) :
    B ∈ slots w (living W f J ∩ f i) (adj H (living W f J \ f i))
      (living W f Q ∩ f k₀) := by
  obtain ⟨hb,hm⟩ := mem_filter.mp hb
  refine mem_filter.mpr ⟨hb,hm.trans (vol_mono hw ?_)⟩
  intro x hx
  obtain ⟨hx,he⟩ := mem_filter.mp hx
  have hc := (mem_sdiff.mp hx).1
  refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨hc,fun h => ?_⟩,he⟩
  have he' : v₀ ∈ adj H (living W f J \ f i) x := he.symm ▸ hv'
  exact disjoint_left.mp (joint_atom_disjoint ho hq hv hk hn) (mem_inter.mp h).1
    (adj_mem.mpr ⟨hc,by rw [pair_comm];exact (adj_mem.mp he').2⟩)

theorem joint_paid_sub {S : Finset (Finset I)} (hS : S ⊆ traceParts W f J i)
    (hw : ∀ v, 0 < w v)
    (ho : ∀ i, Pure H W w T (f i)) (hi : i ∈ J)
    (he : ∀ P ∈ S, ∃ j ∈ P, paidTrace H W w f J i P j) :
    (∑ P ∈ S, 2^⌊left W w f T P⌋₊) ≤ (2 : ℕ)^⌊left W w f T J⌋₊ := by
  let A := living W f J ∩ f i
  let U := living W f J \ f i
  have hr (P : Finset I) : ∃ j, P ∈ S → j ∈ P ∧ paidTrace H W w f J i P j := by
    by_cases hp : P ∈ S
    · obtain ⟨j,hj⟩ := he P hp
      exact ⟨j,fun _ => hj⟩
    exact ⟨i,fun h => (hp h).elim⟩
  choose rep hr using hr
  let F := fun P => f (rep P)
  let g := fun P => living W f P ∩ F P
  have hrep (P) (hp : P ∈ S) : rep P ∈ P := (hr P hp).1
  refine joint_slots hw (fun P => ⌊left W w f T P⌋₊)
    (g:=g) (E:=A) (D₀:=adj H U) (l:=F) ?_ ?_
  · intro P hp Q hq hn
    obtain ⟨v,hv,h⟩ := joint_atom_sep (hS hp) (hS hq) hn (hrep P hp) (hrep Q hq)
    by_cases h₁ : v ∈ f (rep P)
    · have h₂ : v ∉ f (rep Q) := fun h₂ => h (iff_of_true h₁ h₂)
      obtain ⟨B,hb,hv',hs⟩ := (hr P hp).2 v hv h₁
      exact ⟨B,hb,joint_transfer hw ho (hS hq) (hrep Q hq) hv h₂ hb hv',
        fun he' => h₂ (he'.mp hs hv')⟩
    have h₂ : v ∈ f (rep Q) := by_contra fun h₂ => h (iff_of_false h₁ h₂)
    obtain ⟨B,hb,hv',hs⟩ := (hr Q hq).2 v hv h₂
    exact ⟨B,joint_transfer hw ho (hS hp) (hrep P hp) hv h₁ hb hv',hb,
      fun he' => h₁ (he'.mpr hs hv')⟩
  intro P hp
  have hg : g P ⊆ A := by
    refine inter_subset_left.trans ?_
    exact subset_inter (living_sub (traceParts_info (hS hp)).2.1) (traceParts_living (hS hp))
  have hs : mass w (A \ g P) = mass w A - mass w (g P) := by
    unfold mass
    exact sum_sdiff_eq_sub hg
  have h₁ : mass w (g P) = left W w f T P := active_left ho (hrep P hp)
  have h₂ : mass w A = left W w f T J := active_left ho hi
  have hn : 0 ≤ left W w f T P :=
    h₁ ▸ (show 0 ≤ mass w (g P) from sum_nonneg fun v _ => (hw v).le)
  linarith only [hs,h₁,h₂,Nat.floor_le hn,Nat.lt_floor_add_one (left W w f T J)]
theorem joint_paid (hw : ∀ v, 0 < w v)
    (ho : ∀ i, Pure H W w T (f i)) (hi : i ∈ J)
    (he : ∀ P ∈ traceParts W f J i, ∃ j ∈ P, paidTrace H W w f J i P j) :
    (∑ P ∈ traceParts W f J i, 2^⌊left W w f T P⌋₊) ≤ (2 : ℕ)^⌊left W w f T J⌋₊ :=
  joint_paid_sub Subset.rfl hw ho hi he

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
