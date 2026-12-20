param([switch]$KernelCover)
$ErrorActionPreference = 'Stop'
$previousPath = $env:LEAN_PATH
$work = Join-Path ([IO.Path]::GetTempPath()) ('cube4-check-' + [guid]::NewGuid())
New-Item -ItemType Directory -Path $work | Out-Null
Copy-Item -Path "$PSScriptRoot/*.lean","$PSScriptRoot/lean-toolchain","$PSScriptRoot/lakefile.toml","$PSScriptRoot/crosscheck.py" -Destination $work
Push-Location $work
try {
    $env:LEAN_PATH = ''
    lake build Proofs replay
    if ($LASTEXITCODE -ne 0) { throw 'Proof build failed' }
    if ($KernelCover) {
        lake env python -IBS "$PSScriptRoot/run_batches.py" "$work/batches"
        if ($LASTEXITCODE -ne 0) { throw 'Compact cover failed' }
    } else {
        python -IBS "$PSScriptRoot/emit.py"
        if ($LASTEXITCODE -ne 0) { throw 'Compact cover arithmetic failed' }
    }
    $errorsFound = lake env lean Tamper.lean 2>&1 | Out-String
    if ($LASTEXITCODE -ne 1 -or ([regex]::Matches($errorsFound,'error:')).Count -ne 2 -or ([regex]::Matches($errorsFound,'is false')).Count -ne 2) {
        throw "Unexpected tamper diagnostics $errorsFound"
    }
    Write-Output 'PASS two false propositions rejected'
    # Windows PowerShell 5.1 turns expected native stderr into terminating errors.
    # Inspect the status and usage text explicitly for both controls.
    $ErrorActionPreference = 'Continue'
    $typo = & .lake/build/bin/replay.exe --tampr 2>&1 | Out-String
    if ($LASTEXITCODE -ne 64 -or $typo -notmatch 'Usage: replay') { throw 'Typo accepted' }
    $extra = & .lake/build/bin/replay.exe --tamper extra 2>&1 | Out-String
    if ($LASTEXITCODE -ne 64 -or $extra -notmatch 'Usage: replay') { throw 'Extra argument accepted' }
    $ErrorActionPreference = 'Stop'
    Write-Output 'PASS invalid arguments rejected'
    & .lake/build/bin/replay.exe
    if ($LASTEXITCODE -ne 0) { throw 'Full replay failed' }
    $bad = & .lake/build/bin/replay.exe --tamper
    if ($LASTEXITCODE -ne 1 -or $bad -ne 'Unresolved subdivision') {
        throw 'Unexpected tightened bound result'
    }
    Write-Output 'PASS tightened bound rejected'
    python -IBS crosscheck.py
    if ($LASTEXITCODE -ne 0) { throw 'Python cross-check failed' }
} finally {
    $env:LEAN_PATH = $previousPath
    Pop-Location
    Write-Output "Build directory $work"
}
