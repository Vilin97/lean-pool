/-
Copyright (c) 2026 Bibek Nagpal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bibek Nagpal
-/

module

public import LeanPool.NanofluidFormal.Closures
public import LeanPool.NanofluidFormal.SensitivityBound
public import LeanPool.NanofluidFormal.SensitivityPaper
public import LeanPool.NanofluidFormal.AsymptoticComparison
public import LeanPool.NanofluidFormal.FarField
public import LeanPool.NanofluidFormal.PressureNonexistence
public import LeanPool.NanofluidFormal.ExactSelected
public import LeanPool.NanofluidFormal.ModeBounds
public import LeanPool.NanofluidFormal.PropTwoB
public import LeanPool.NanofluidFormal.PressureElimination
public import LeanPool.NanofluidFormal.GlobalODE
public import LeanPool.NanofluidFormal.PropTwoFamily
public import LeanPool.NanofluidFormal.Digamma
public import LeanPool.NanofluidFormal.ExactThreshold
public import LeanPool.NanofluidFormal.FlatDecay
public import LeanPool.NanofluidFormal.HermiteSelected
public import LeanPool.NanofluidFormal.SelectedUniqueness
public import LeanPool.NanofluidFormal.Truncation
public import LeanPool.NanofluidFormal.SlowMode
public import LeanPool.NanofluidFormal.SelectedGeneral
public import LeanPool.NanofluidFormal.ShiftedSelected
public import LeanPool.NanofluidFormal.CriticalValue
public import LeanPool.NanofluidFormal.FastMode
public import LeanPool.NanofluidFormal.HermiteAll
public import LeanPool.NanofluidFormal.StartupSpectral
public import LeanPool.NanofluidFormal.KummerBasis
public import LeanPool.NanofluidFormal.StartupEvolution
public import LeanPool.NanofluidFormal.GroundStateExistence
public import LeanPool.NanofluidFormal.StartupGrowth
public import LeanPool.NanofluidFormal.HeatKernel
public import LeanPool.NanofluidFormal.StartupExplicit
public import LeanPool.NanofluidFormal.StartupConstant
public import LeanPool.NanofluidFormal.Uniqueness
public import LeanPool.NanofluidFormal.NuNumeric
public import LeanPool.NanofluidFormal.MuStarNumeric
public import LeanPool.NanofluidFormal.Spectrum

/-!
# Selection, resonance and start-up in nanofluid boundary-layer energy equations

Source: url:https://github.com/bibek-nagpal/nanofluid-boundary-layer-analysis
Authors: Bibek Nagpal
Status: verified
Main declarations: `Nanofluid.Spectrum.prop4_spectrum`, `Nanofluid.Uniqueness.prop4_S0_wellposed`
Tags: ode, boundary-value-problem, sturm-liouville, parabolic-pde, hermite-functions
MSC: 34B40, 34B24, 35K20, 33C15
-/

