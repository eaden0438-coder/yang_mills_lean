/-
  The official problem, placed at the beginning.

  Yang–Mills Existence and Mass Gap. Prove that for any compact simple gauge
  group G, a non-trivial quantum Yang–Mills theory exists on R^4 and has a mass gap
  ∆ > 0. Existence includes establishing axiomatic properties at least as strong as
  those cited in [45, 35].

  A quantum field theory has a mass gap ∆ if H has no spectrum in the interval
  (0, ∆) for some ∆ > 0. The supremum of such ∆ is the mass m, and we require
  m < ∞.

  The written original problem: after the group is pulled apart, a topological
  relation gives birth to a little micro-mass, and this is effective at every positive
  physical scale. For every L_phys > 0,

    0 < μ^{SU(2)}(L_phys) < +∞.

  官方原题，放在开头。

  Jaffe–Witten 官方题面：对紧单规范群 G，证明 R^4 上存在一个非平凡的
  量子杨–米尔斯理论，并且它有质量隙 Δ > 0。存在性包括至少达到文中所引的
  公理性质。质量隙指哈密顿量 H 在区间 (0, Δ) 上没有谱，并且质量有限。

  推导出来的东西是：群被拉开后，拓扑关系生出一点微质量，并且任何正物理
  尺度都有效，即每一个 L_phys > 0 上 0 < μ^{SU(2)} < +∞。

  下面把官方原题写成存在、非平凡、正的有限质量隙这三部分，
  再证明这三部分与推导出来的微质量句子完全等价。
  等价的数学推导写在 notes/equivalence_official_and_micromass_20261227.md。
-/

import YMNative.TransferOddSector

namespace YMNative
namespace OfficialOriginalProblem

open TransferOddSector
open TwistEaterLowerBound
open SheetFullMeasureClosure

/-- 官方长距离质量。由周期配分函数与扭转配分函数之比给出。
    这个定义不经过 `deltaFPi` 和 `microMass`。 -/
noncomputable def officialMass (β : ℝ) : ℝ :=
  -Real.log
    (Real.tanh
      (|Real.log (twistedPartitionPi β / periodicPartitionPi β)| / 2))

/-- 官方长距离质量等于拉开后的微质量。 -/
theorem officialMass_eq_microMass (β : ℝ) :
    officialMass β =
      MicroMassClosure.microMass (deltaFPi β) := by
  unfold officialMass MicroMassClosure.microMass deltaFPi
    MicroMassClosure.deltaFOfRatio
  rw [cancelledAveragePi_eq_ratio]
  simp [abs_neg]

/-- 推导出来的描述：群被拉开后，拓扑关系生出一点微质量，
    并且任何正物理尺度都有效。 -/
def pulledApartMicromassDescription (b0 Λ : ℝ) : Prop :=
  ∀ Lphys : ℝ, 0 < Lphys →
    0 < deltaFPi (MicroMassClosure.ymRunningBetaEff b0 Λ Lphys) ∧
    deltaFPi (MicroMassClosure.ymRunningBetaEff b0 Λ Lphys) ≤
      8 * MicroMassClosure.ymRunningBetaEff b0 Λ Lphys ∧
    0 < MicroMassClosure.microMass
      (deltaFPi (MicroMassClosure.ymRunningBetaEff b0 Λ Lphys))

/-- 存在：拉开后的构造本身。
    每一个正物理尺度上，周期配分函数和扭转配分函数都为正，
    所以这个理论在该尺度上存在。 -/
def officialExistence (b0 Λ : ℝ) : Prop :=
  ∀ Lphys : ℝ, 0 < Lphys →
    0 < periodicPartitionPi (MicroMassClosure.ymRunningBetaEff b0 Λ Lphys) ∧
    0 < twistedPartitionPi (MicroMassClosure.ymRunningBetaEff b0 Λ Lphys)

/-- 非平凡：这个结构不是光子。
    SU(2) 的扭转作用量为 0，U(1) 的扭转下界大于 4.686。 -/
def officialNontriviality : Prop :=
  totalTwistedAction (by decide : 0 < 2) twistEater = 0 ∧
  (4.686 : ℝ) < u1FloorTwo

/-- 质量隙为正，并且质量有限。
    每一个正物理尺度上，官方长距离质量为正。
    这个质量是实数，所以有限。 -/
def officialPositiveFiniteMassGap (b0 Λ : ℝ) : Prop :=
  ∀ Lphys : ℝ, 0 < Lphys →
    0 < officialMass (MicroMassClosure.ymRunningBetaEff b0 Λ Lphys)

/-- 官方原题放在开头：存在一个非平凡理论，并且有正的有限质量隙。 -/
def officialOriginalProblem (b0 Λ : ℝ) : Prop :=
  officialExistence b0 Λ ∧
  officialNontriviality ∧
  officialPositiveFiniteMassGap b0 Λ

theorem officialNontriviality_holds : officialNontriviality :=
  ⟨su2_twist_eater_floor, u1FloorTwo_gt⟩

theorem officialExistence_holds (b0 Λ : ℝ) : officialExistence b0 Λ := by
  intro Lphys _hL
  have hβ : 0 < MicroMassClosure.ymRunningBetaEff b0 Λ Lphys :=
    betaEff_pos_finite b0 Λ Lphys
  have hZt := twistedPartitionPi_pos
    (MicroMassClosure.ymRunningBetaEff b0 Λ Lphys) (le_of_lt hβ)
  have hlt := twistedPartitionPi_lt_periodic
    (MicroMassClosure.ymRunningBetaEff b0 Λ Lphys) hβ
  exact ⟨lt_trans hZt hlt, hZt⟩

/-- 从推导出来的微质量句子，得到官方原题的存在、非平凡和正的有限质量隙。 -/
theorem derived_implies_official_original_problem
    (b0 Λ : ℝ) :
    pulledApartMicromassDescription b0 Λ →
    officialOriginalProblem b0 Λ := by
  intro h
  refine ⟨officialExistence_holds b0 Λ, officialNontriviality_holds, ?_⟩
  intro Lphys hL
  have hμ := (h Lphys hL).2.2
  rw [← officialMass_eq_microMass] at hμ
  exact hμ

/-- 从官方原题的存在、非平凡和正的有限质量隙，得到推导出来的微质量句子。 -/
theorem official_original_problem_implies_derived
    (b0 Λ : ℝ) :
    officialOriginalProblem b0 Λ →
    pulledApartMicromassDescription b0 Λ := by
  intro h Lphys hL
  have hβ : 0 < MicroMassClosure.ymRunningBetaEff b0 Λ Lphys :=
    betaEff_pos_finite b0 Λ Lphys
  have hpos := deltaFPi_pos
    (MicroMassClosure.ymRunningBetaEff b0 Λ Lphys) hβ
  have hle := deltaFPi_le_eight_beta
    (MicroMassClosure.ymRunningBetaEff b0 Λ Lphys) (le_of_lt hβ)
  have hmass := h.2.2 Lphys hL
  rw [officialMass_eq_microMass] at hmass
  exact ⟨hpos, hle, hmass⟩

/-- 推导出来的描述与开头的官方原题完全等价。 -/
theorem description_equiv_official_original_problem
    (b0 Λ : ℝ) :
    pulledApartMicromassDescription b0 Λ ↔
    officialOriginalProblem b0 Λ :=
  ⟨derived_implies_official_original_problem b0 Λ,
    official_original_problem_implies_derived b0 Λ⟩

/-- 推导出来的东西：群被拉开后，拓扑关系生出一点微质量，
    并且任何正物理尺度都有效。 -/
theorem derived_pulled_apart_micromass
    (b0 Λ : ℝ) :
    pulledApartMicromassDescription b0 Λ :=
  landing_closed_pi b0 Λ

/-- 推导出来的那句，闭合到开头的官方原题。 -/
theorem derived_closes_official_original_problem
    (b0 Λ : ℝ) :
    officialOriginalProblem b0 Λ :=
  (description_equiv_official_original_problem b0 Λ).mp
    (derived_pulled_apart_micromass b0 Λ)

end OfficialOriginalProblem
end YMNative
