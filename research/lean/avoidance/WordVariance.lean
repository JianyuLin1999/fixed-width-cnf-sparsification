import WordAvg

/-!
# Variance under a unit coordinate bound
-/
namespace Flagship.Containers.Routing.Sprinkle.Words
open Finset Function Filter Fragments
open scoped Classical Topology
noncomputable section
variable {ι J V : Type} [Fintype ι] [Fintype J] [Fintype V]
variable {r m k n : ℕ} {t s p c q δ a b ε : ℝ}

variable [Nonempty J]

def quiet (f : (ι → J) → ℝ) :=
  ∀ (x y : ι → J) (i : ι), (∀ j, j ≠ i → x j = y j) → f x ≤ f y + 1

def reads (f : (ι → J) → ℝ) (S : Finset ι) :=
  ∀ x y, (∀ i ∈ S, x i = y i) → f x = f y

def mute (f : (ι → J) → ℝ) (i : ι) (x : ι → J) : ℝ :=
  avg (fun y => f (update x i y))

variable {f : (ι → J) → ℝ} {S : Finset ι}

omit [Fintype ι] in
theorem quiet_mute (h : quiet f) (i : ι) : quiet (mute f i) := by
  intro x y j hj
  have h₁ : ∀ a : J, f (update x i a) ≤ f (update y i a) + 1 := by
    intro a
    apply h _ _ j
    intro u hu
    rcases eq_or_ne u i with e|e
    · simp [e]
    · simpa [update_of_ne e] using hj u hu
  exact (avg_le h₁).trans_eq (by rw [avg_add,avg_const]; rfl)

omit [Fintype ι] [Nonempty J] in
theorem reads_mute (i : ι) (h : reads f (insert i S)) : reads (mute f i) S := by
  intro x y hh
  unfold mute
  congr 1
  funext a
  apply h
  intro j hj
  rcases eq_or_ne j i with e|e
  · simp [e]
  · simpa [update_of_ne e] using hh j ((mem_insert.mp hj).resolve_left e)

omit [Fintype ι] in
theorem quiet_moment (h : quiet f) (i : ι) (x : ι → J) :
    avg (fun a => (f (update x i a))^2) ≤ (mute f i x)^2 + 1 := by
  let g (a : J) := f (update x i a)
  have h' (a b : J) : g a ≤ g b + 1 :=
    h _ _ i (by intro j hj; simp [update_of_ne hj])
  have h₁ : ∀ a, (g a - avg g)^2 ≤ 1^2 := by
    intro a
    apply sq_le_sq'
    · have h₂ := avg_le (fun b => h' b a)
      rw [avg_const] at h₂
      linarith
    · have h₂ := avg_le (fun b => h' a b)
      rw [avg_const,avg_add,avg_const] at h₂
      linarith
  have h₂ := avg_le h₁
  rw [avg_centre,avg_const] at h₂
  change avg (fun a => (g a)^2) ≤ (avg g)^2 + 1
  linarith

theorem moment_by_size (S : Finset ι) (f : (ι → J) → ℝ) (h : quiet f) (ho : reads f S) :
    avg (fun x => (f x)^2) ≤ (avg f)^2 + S.card := by
  induction S using Finset.induction_on generalizing f with
  | empty =>
    let x : ι → J := Classical.arbitrary _
    have hf : f = fun _ => f x := funext fun y => ho y _ (by simp)
    rw [hf,avg_const,avg_const]
    simp
  | @insert i U hi ih =>
    have h₁ := avg_le (quiet_moment h i)
    rw [avg_change i (fun x => (f x)^2),avg_add,avg_const] at h₁
    have h₂ := ih _ (quiet_mute h i) (reads_mute i ho)
    have hh : avg (mute f i) = avg f := avg_change i f
    rw [hh] at h₂
    rw [card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
    linarith

theorem variance (h : quiet f) :
    avg (fun x => (f x-avg f)^2) ≤ Fintype.card ι := by
  rw [avg_centre,sub_le_iff_le_add,add_comm,← card_univ]
  exact moment_by_size _ f h fun x y hi => congrArg _ (funext fun i => hi i (mem_univ i))

end
end Flagship.Containers.Routing.Sprinkle.Words
