import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.Ring

/-!
# Primitive cycle bases of every length at least three for MathOverflow 513069

Source: https://mathoverflow.net/questions/513069
-/

namespace MO513069

/-- The operation of the question, including the specified value at `(0, 0)`. -/
def advance (a b : ℕ) : ℕ := a * b % (a + b)

/-- Advance one position in a cyclic tuple. -/
def next {N : ℕ} (hN : 0 < N) (i : Fin N) : Fin N :=
  ⟨(i.val + 1) % N, Nat.mod_lt _ hN⟩

private def offset {N : ℕ} (i : Fin N) : ℕ :=
  if i.val + 1 = N then 2 * N else i.val

private theorem offset_le {N : ℕ} (i : Fin N) : offset i ≤ 2 * N := by
  unfold offset
  split <;> omega

private theorem offset_injective (N : ℕ) : Function.Injective (@offset N) := by
  intro i j hij
  apply Fin.ext
  unfold offset at hij
  split at hij <;> split at hij <;> omega

private theorem adjacent_offset {N : ℕ} (hN : 3 ≤ N) (i : Fin N) :
    offset i + offset (next (by omega) i) =
      if i.val + 1 = N then 2 * N else if i.val + 2 = N then 2 * N + i.val else 2 * i.val + 1 := by
  by_cases hi : i.val + 1 = N
  · simp [offset, next, hi, show 1 ≠ N by omega]
  · have hn : i.val + 1 < N := by omega
    have hv : (next (by omega) i).val = i.val + 1 := Nat.mod_eq_of_lt hn
    by_cases hj : i.val + 2 = N
    · simp [offset, hi, hv, hj, add_comm]
    · simp [offset, hi, hv, hj]
      omega

private theorem adjacent_offset_injective (N : ℕ) (hN : 3 ≤ N) :
    Function.Injective (fun i : Fin N => offset i + offset (next (by omega) i)) := by
  intro i j hij
  apply Fin.ext
  change offset i + offset (next (by omega) i) =
    offset j + offset (next (by omega) j) at hij
  rw [adjacent_offset hN, adjacent_offset hN] at hij
  repeat' split at hij
  all_goals omega

private theorem coprime_of_affine_lt {K B x y : ℕ}
    (hdiv : ∀ d : ℕ, 0 < d → d ≤ B → d ∣ K)
    (hxy : x < y) (hbound : y - x ≤ B) :
    (K * x + 1).Coprime (K * y + 1) := by
  let g := Nat.gcd (K * x + 1) (K * y + 1)
  have gx : g ∣ K * x + 1 := Nat.gcd_dvd_left _ _
  have gy : g ∣ K * y + 1 := Nat.gcd_dvd_right _ _
  have hcop : (K * x + 1).Coprime K := by simp [Nat.coprime_mul_left_add_left]
  have gK := hcop.of_dvd_left gx
  have hdiff : g ∣ K * (y - x) := by
    simpa [Nat.mul_sub_left_distrib] using Nat.dvd_sub gy gx
  have gd : g ∣ y - x := gK.dvd_mul_left.mp hdiff
  exact Nat.eq_one_of_dvd_coprimes gK (dvd_refl g) (gd.trans (hdiv _ (by omega) hbound))

private theorem coprime_of_affine_ne {K B x y : ℕ}
    (hdiv : ∀ d : ℕ, 0 < d → d ≤ B → d ∣ K)
    (hxy : x ≠ y) (hb : y - x ≤ B) (hb' : x - y ≤ B) :
    (K * x + 1).Coprime (K * y + 1) := by
  rcases lt_or_gt_of_ne hxy with h | h
  · exact coprime_of_affine_lt hdiv h hb
  · exact (coprime_of_affine_lt hdiv h hb').symm

private theorem solve_congruence {a m : ℕ} (hm : 0 < m) (ha : m.Coprime a) (b : ℕ) :
    ∃ z : ℕ, a * z ≡ b [MOD m] := by
  let f (j : Fin m) : Fin m := ⟨(a * j.val) % m, Nat.mod_lt _ hm⟩
  have hf : Function.Injective f := by
    intro j k hjk
    have hmod : a * j.val ≡ a * k.val [MOD m] := congrArg Fin.val hjk
    have h := Nat.ModEq.cancel_left_of_coprime ha hmod
    apply Fin.ext
    simpa [Nat.ModEq, Nat.mod_eq_of_lt j.isLt, Nat.mod_eq_of_lt k.isLt] using h
  obtain ⟨j, hj⟩ := (Finite.injective_iff_surjective.mp hf) ⟨b % m, Nat.mod_lt _ hm⟩
  exact ⟨j.val, congrArg Fin.val hj⟩

private theorem odd_crt {N : ℕ} (m r : Fin N → ℕ)
    (hm : ∀ i, 0 < m i) (hodd : ∀ i, (m i).Coprime 2)
    (hpair : ∀ i j, i ≠ j → (m i).Coprime (m j)) :
    ∃ s : ℕ, 0 < s ∧ s ≡ 1 [MOD 2] ∧ ∀ i, s ≡ r i [MOD m i] := by
  classical
  let modulus (i : Option (Fin N)) := i.elim 2 m
  let residue (i : Option (Fin N)) := i.elim 1 r
  have hpos : ∀ i ∈ (Finset.univ : Finset (Option (Fin N))), modulus i ≠ 0 := by
    intro i _
    cases i with
    | none => exact (by decide : (2 : ℕ) ≠ 0)
    | some i => exact (hm i).ne'
  have hcop : Set.Pairwise (↑(Finset.univ : Finset (Option (Fin N))))
      (Function.onFun Nat.Coprime modulus) := by
    intro i _ j _ hij
    cases i with
    | none => cases j with
      | none => exact (hij rfl).elim
      | some j => exact (hodd j).symm
    | some i => cases j with
      | none => exact hodd i
      | some j => exact hpair i j (fun h => hij (congrArg some h))
  let s := Nat.chineseRemainderOfFinset residue modulus Finset.univ hpos hcop
  have hpar : (s : ℕ) ≡ 1 [MOD 2] := s.property none (Finset.mem_univ _)
  have hsp : 0 < (s : ℕ) := by
    by_contra! h
    have h0 : (s : ℕ) = 0 := by omega
    rw [h0] at hpar
    exact (by decide : ¬(0 ≡ 1 [MOD 2])) hpar
  exact ⟨s, hsp, hpar, fun i => s.property (some i) (Finset.mem_univ _)⟩

/-- A primitive cycle basis has pairwise distinct entries and common gcd one.
A positive dilation of the tuple is a cycle for the operation of the question. -/
def IsPrimitiveCycleBasis {N : ℕ} (hN : 0 < N) (a : Fin N → ℕ) : Prop :=
  Function.Injective a ∧ (∀ i, 0 < a i) ∧ (∀ d : ℕ, (∀ i, d ∣ a i) → d = 1) ∧
    ∃ s : ℕ, 0 < s ∧ ∀ i, advance (s * a i) (s * a (next hN i)) = s * a (next hN (next hN i))

/-- There are infinitely many different primitive cycle bases of every length `N ≥ 3`. -/
theorem infinitely_many_primitive_bases (N : ℕ) (hN : 3 ≤ N) :
    ∃ family : ℕ → Fin N → ℕ, Function.Injective family ∧
      ∀ t, IsPrimitiveCycleBasis (by omega) (family t) := by
  let M := 2 * (4 * N).factorial
  have hM : 0 < M := Nat.mul_pos (by decide) (Nat.factorial_pos _)
  have hdM (d : ℕ) (hd : 0 < d) (hb : d ≤ 4 * N) : d ∣ M :=
    dvd_mul_of_dvd_right (Nat.dvd_factorial hd hb) _
  let family (t : ℕ) (i : Fin N) := 2 * M * (t + (2 * N + 1) + offset i) + 1
  let i0 : Fin N := ⟨0, by omega⟩
  let i1 : Fin N := ⟨1, by omega⟩
  refine ⟨family, ?_, ?_⟩
  · intro t u h
    have h0 := congrFun h i0
    dsimp only [family] at h0
    have h1 := Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (by decide : 0 < 2) hM)
      (Nat.add_right_cancel h0)
    omega
  · intro t
    let T := t + (2 * N + 1)
    let a := family t
    let e (i : Fin N) := next (by omega) i
    let m (i : Fin N) := M * (T + T + (offset i + offset (e i))) + 1
    have ha_pos (i : Fin N) : 0 < a i := Nat.succ_pos _
    have hab (i j : Fin N) (hij : i ≠ j) : (a i).Coprime (a j) := by
      apply coprime_of_affine_ne (B := 4 * N)
      · intro d hd hb
        exact dvd_mul_of_dvd_right (hdM d hd hb) _
      · intro h
        exact hij (offset_injective N (Nat.add_left_cancel h))
      · have := offset_le j
        omega
      · have := offset_le i
        omega
    have hn (i : Fin N) : i ≠ e i := by
      intro hi
      have h := congrArg Fin.val hi
      change i.val = (i.val + 1) % N at h
      by_cases hs : i.val + 1 < N
      · rw [Nat.mod_eq_of_lt hs] at h
        omega
      · rw [show i.val + 1 = N by omega, Nat.mod_self] at h
        omega
    have hsums (i : Fin N) : a i + a (e i) = 2 * m i := by
      dsimp [a, family, m, T]
      ring
    have hlt (i : Fin N) : a (e (e i)) < a i + a (e i) := by
      have hb := offset_le (e (e i))
      have hlow : T + offset (e (e i)) < (T + offset i) + (T + offset (e i)) := by
        dsimp only [T]
        omega
      have hmul := Nat.mul_lt_mul_of_pos_left hlow (Nat.mul_pos (by decide : 0 < 2) hM)
      change 2 * M * (T + offset (e (e i))) + 1 <
        2 * M * (T + offset i) + 1 + (2 * M * (T + offset (e i)) + 1)
      simp only [Nat.mul_add] at hmul ⊢
      omega
    have hm_pos (i : Fin N) : 0 < m i := Nat.succ_pos _
    have hm_odd (i : Fin N) : (m i).Coprime 2 := by
      dsimp only [m, M]
      rw [mul_assoc, Nat.coprime_mul_left_add_left]
      simp
    have hm_pair (i j : Fin N) (hij : i ≠ j) : (m i).Coprime (m j) := by
      apply coprime_of_affine_ne (B := 4 * N)
      · exact hdM
      · intro h
        exact hij (adjacent_offset_injective N hN (Nat.add_left_cancel h))
      · have := offset_le j
        have := offset_le (e j)
        omega
      · have := offset_le i
        have := offset_le (e i)
        omega
    have ha_odd (i : Fin N) : a i ≡ 1 [MOD 2] := by
      unfold Nat.ModEq
      dsimp only [a, family]
      rw [mul_assoc]
      omega
    have hlocal (i : Fin N) : ∃ r : ℕ, (a i * a (e i)) * r ≡ a (e (e i)) [MOD m i] := by
      have hc := hab i (e i) (hn i)
      have hdiv : m i ∣ a i + a (e i) := by
        rw [hsums]
        exact dvd_mul_left _ _
      have hca : (a i).Coprime (a i + a (e i)) := Nat.coprime_self_add_right.mpr hc
      have hcb : (a (e i)).Coprime (a i + a (e i)) := Nat.coprime_add_self_right.mpr hc.symm
      exact solve_congruence (hm_pos i)
        (Nat.coprime_mul_iff_left.mpr ⟨hca.of_dvd_right hdiv, hcb.of_dvd_right hdiv⟩).symm _
    choose r hr using hlocal
    obtain ⟨s, hsp, hsodd, hs⟩ := odd_crt m r hm_pos hm_odd hm_pair
    refine ⟨?_, ha_pos, ?_, s, hsp, ?_⟩
    · intro i j h
      have h1 := Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (by decide : 0 < 2) hM)
        (Nat.add_right_cancel h)
      exact offset_injective N (Nat.add_left_cancel h1)
    · intro d hd
      have h01 : i0 ≠ i1 := fun h => (by decide : (0 : ℕ) ≠ 1) (congrArg Fin.val h)
      exact Nat.eq_one_of_dvd_coprimes (hab i0 i1 h01) (hd i0) (hd i1)
    · intro i
      have hp : s * (a i * a (e i)) ≡ a (e (e i)) [MOD 2] := by
        simpa using ((hsodd.mul ((ha_odd i).mul (ha_odd (e i)))).trans (ha_odd (e (e i))).symm)
      have hx : s * (a i * a (e i)) ≡ a (e (e i)) [MOD m i] := by
        simpa [mul_comm] using ((hs i).mul_left (a i * a (e i))).trans (hr i)
      have h := (Nat.modEq_and_modEq_iff_modEq_mul (hm_odd i).symm).mp ⟨hp, hx⟩
      rw [← hsums] at h
      have hmod : (s * (a i * a (e i))) % (a i + a (e i)) = a (e (e i)) :=
        Eq.trans h (Nat.mod_eq_of_lt (hlt i))
      change (s * a i * (s * a (e i))) % (s * a i + s * a (e i)) = s * a (e (e i))
      rw [← Nat.mul_add, show s * a i * (s * a (e i)) = s * (s * (a i * a (e i))) by ac_rfl,
        Nat.mul_mod_mul_left, hmod]

/-- The resulting orbit has least positive period `N`. -/
theorem IsPrimitiveCycleBasis.exists_exact_period {N : ℕ} (hN : 0 < N)
    {a : Fin N → ℕ} (ha : IsPrimitiveCycleBasis hN a) :
    ∃ u : ℕ → ℕ, (∀ n, u (n + 2) = advance (u n) (u (n + 1))) ∧
      (∀ n, u (n + N) = u n) ∧ (∀ p, u p = u 0 → N ∣ p) := by
  obtain ⟨hinj, _, _, s, hsp, hstep⟩ := ha
  let index (n : ℕ) : Fin N := ⟨n % N, Nat.mod_lt _ hN⟩
  have hnext (n : ℕ) : index (n + 1) = next hN (index n) := by
    apply Fin.ext
    change (n + 1) % N = (n % N + 1) % N
    rw [Nat.add_mod n 1 N, Nat.add_mod (n % N) 1 N, Nat.mod_mod]
  refine ⟨fun n => s * a (index n), ?_, ?_, ?_⟩
  · intro n
    change s * a (index ((n + 1) + 1)) = advance (s * a (index n)) (s * a (index (n + 1)))
    rw [hnext (n + 1), hnext n]
    exact (hstep (index n)).symm
  · intro n
    have h : index (n + N) = index n := Fin.ext (Nat.add_mod_right n N)
    exact congrArg (fun i => s * a i) h
  · intro p hp
    have h := congrArg Fin.val (hinj (Nat.eq_of_mul_eq_mul_left hsp hp))
    exact Nat.dvd_of_mod_eq_zero (h.trans (Nat.zero_mod N))

/-- Positive fixed points all normalize to the single primitive basis `(1)`. -/
theorem only_primitive_fixed_point (a : Fin 1 → ℕ)
    (ha : IsPrimitiveCycleBasis (by decide) a) : a = fun _ => 1 := by
  funext i
  apply ha.2.2.1
  intro j
  rw [Subsingleton.elim j i]

theorem primitive_fixed_point : IsPrimitiveCycleBasis (N := 1) (by decide) (fun _ => 1) := by
  exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => Nat.zero_lt_one,
    fun _ hd => Nat.eq_one_of_dvd_one (hd 0), 1, by decide, fun _ => rfl⟩

/-- Commutativity rules out proper two-cycles. -/
theorem no_two_cycle (a b : ℕ) (hab : advance a b = a) (hba : advance b a = b) : a = b := by
  calc
    a = advance a b := hab.symm
    _ = advance b a := by simp [advance, Nat.mul_comm, Nat.add_comm]
    _ = b := hba

#print axioms MO513069.infinitely_many_primitive_bases
#print axioms MO513069.IsPrimitiveCycleBasis.exists_exact_period
#print axioms MO513069.only_primitive_fixed_point
#print axioms MO513069.primitive_fixed_point
#print axioms MO513069.no_two_cycle

end MO513069
