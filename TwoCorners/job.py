"""Limit the entire Windows job including the compiler and replay processes."""
import os
import sys

CAP = 4 * 1024**3


def install():
    if os.name != 'nt':
        raise RuntimeError('This harness uses Windows Job Objects.')
    import ctypes as ct
    from ctypes.wintypes import DWORD, HANDLE, BOOL
    if ct.sizeof(ct.c_void_p) != 8:
        raise RuntimeError("Use 64-bit Python")
    Size = ct.c_size_t
    class Basic(ct.Structure):
        _fields_ = [('process_time',ct.c_int64), ('job_time',ct.c_int64), ('flags',DWORD),
                    ('minws',Size), ('maxws',Size), ('active',DWORD), ('affinity',Size),
                    ('priority',DWORD), ('scheduling',DWORD)]
    class Extended(ct.Structure):
        _fields_ = [('basic',Basic), ('iocounters',ct.c_uint64*6),
                    ('process_limit',Size), ('job_limit',Size),
                    ('peak_process',Size), ('peak_job',Size)]
    kernel = ct.WinDLL('kernel32', use_last_error=True)
    def api(name, result, *types):
        fn = getattr(kernel,name)
        fn.argtypes, fn.restype = types, result
        return fn
    def check(value):
        if not value:
            raise ct.WinError(ct.get_last_error())
        return value
    create = api('CreateJobObjectW',HANDLE,ct.c_void_p,ct.c_wchar_p)
    setinfo = api('SetInformationJobObject',BOOL,HANDLE,ct.c_int,ct.c_void_p,DWORD)
    query = api('QueryInformationJobObject',BOOL,HANDLE,ct.c_int,ct.c_void_p,DWORD,ct.c_void_p)
    attach = api('AssignProcessToJobObject',BOOL,HANDLE,HANDLE)
    current = api('GetCurrentProcess',HANDLE)
    job = check(create(None,None))
    info = Extended()
    info.basic.flags = 0x200  # JOB_OBJECT_LIMIT_JOB_MEMORY
    info.job_limit = CAP
    check(setinfo(job,9,ct.byref(info),ct.sizeof(info)))
    check(attach(job,current()))
    def peak():
        check(query(job,9,ct.byref(info),ct.sizeof(info),None))
        if info.job_limit != CAP or not info.basic.flags & 0x200:
            raise RuntimeError("Job cap not applied")
        return info.peak_job
    peak()
    return peak
