#!/usr/bin/env bash
A=(VIBound VIModel VIPerturb VIEntries VIGram VIMarginBridge)
V=(VIByCase VIBy{0..6} VICheck{0..6} VIPlusVectors)
G=(VIGram{0..7})
S=(VIUpper VIBin VIRay VICloser VIMinimum VISharperBase VISharperPart0 VISharperPart1 VISharper VIBoth)
T=(VITopRay VITopBound VITopWitness VICeilingBase VICeilingPart0 VICeilingPart1 VICeiling VIExtremes)
all=("${A[@]}" "${V[@]}" "${G[@]}" VIFloor "${S[@]}" "${T[@]}")
